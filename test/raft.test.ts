import { test } from "node:test";
import assert from "node:assert/strict";
import { RaftCluster } from "../src/cluster";
import {
  RPC_PROTOCOL_VERSION,
  commandEntry,
  configEntry,
  decodePersistedState,
  decodeRaftMessage,
  noopEntry,
} from "../src/codec";
import { KVStateMachine } from "../src/kv";
import { RaftNode, type IndexedEntry, type NodeReady, type RaftMessage } from "../src/node";
import { WAL_FORMAT_VERSION, type PersistedState } from "../src/storage";
import {
  canAcceptSnapshot,
  canApplyNextEntry,
  canCompactLog,
  canCompactUnderGate,
  canCompleteClientProposal,
  canExposeLocalRead,
  canRestoreSnapshot,
  canSendAppendResponse,
  canSendInstallSnapshotResponse,
  canSendVoteResponse,
  computeCommitIndex,
  computeJointCommitIndex,
  countVotes,
  findFirstConflict,
  findQuorumOverlap,
  hasValidConfigAfterPrefix,
  hasValidMembers,
  isJointQuorum,
  isQuorum,
  isValidVotingConfig,
  mergeLog,
  type LogEntry,
} from "../src/raft";

/** Drive Stage 2 (confirmPersist when persisted) + Stage 3 (sequential apply) on a direct RaftNode. */
function driveReady(
  node: RaftNode,
  ready: NodeReady,
  onApply?: (entry: IndexedEntry) => void,
): { released: NodeReady; applied: IndexedEntry[] } {
  let released = ready;
  if (ready.persist) {
    assert.equal(node.gatePhase, "awaiting_persist");
    assert.equal(ready.messages.length, 0, "Stage 1 must emit zero messages before confirmPersist()");
    assert.equal(ready.committedEntries.length, 0);
    released = node.confirmPersist();
    assert.equal(node.gatePhase, "ready");
  } else {
    assert.equal(node.gatePhase, "ready");
  }
  const applied: IndexedEntry[] = [];
  let next = node.nextEntryToApply();
  while (next !== null) {
    onApply?.(next);
    assert.equal(node.confirmApplied(next.index), true);
    applied.push(next);
    next = node.nextEntryToApply();
  }
  return { released, applied };
}

test("constructive quorum intersection holds across cluster sizes N = 1..51", () => {
  for (let n = 1; n <= 51; n += 2) {
    const qSize = Math.floor(n / 2) + 1;
    // Quorum A: first qSize nodes; Quorum B: last qSize nodes
    const a = Array.from({ length: n }, (_, i) => i < qSize);
    const b = Array.from({ length: n }, (_, i) => i >= n - qSize);
    assert.equal(isQuorum(countVotes(a), n), true);
    assert.equal(isQuorum(countVotes(b), n), true);
    const idx = findQuorumOverlap(a, b);
    assert.equal(a[idx] && b[idx], true);
    assert.equal(idx, n - qSize);
  }
});

test("mergeLog preserves longer matching suffix on reordered AppendEntries (Section 5.3)", () => {
  const followerLog: LogEntry[] = [
    commandEntry(1, "A"),
    commandEntry(1, "B"),
    commandEntry(2, "C"),
  ];
  const stalePrefix: LogEntry[] = [commandEntry(1, "A")];
  assert.equal(findFirstConflict(followerLog, 0, stalePrefix), 1);
  const merged = mergeLog(followerLog, 0, stalePrefix);
  assert.deepEqual(merged, followerLog);
});

test("mergeLog truncates only from the first conflicting term on divergence", () => {
  const followerLog: LogEntry[] = [
    commandEntry(1, "A"),
    commandEntry(1, "B"),
    commandEntry(1, "OLD"),
  ];
  const incoming: LogEntry[] = [
    commandEntry(1, "B"),
    commandEntry(3, "NEW"),
  ];
  assert.equal(findFirstConflict(followerLog, 1, incoming), 1);
  const merged = mergeLog(followerLog, 1, incoming);
  assert.deepEqual(merged, [
    commandEntry(1, "A"),
    commandEntry(1, "B"),
    commandEntry(3, "NEW"),
  ]);
});

test("Raft Figure 8: verified core refuses to commit old-term majority entry; fault-injected core violates StateMachineSafety", () => {
  function runFigure8(disableFigure8Rule: boolean) {
    const c = new RaftCluster({ disableFigure8Rule });
    // Term 1: s1 wins with {s1, s2}, appends (1, "A") locally only
    c.timeout("s1");
    c.deliverRequestVote({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 });
    c.deliverVoteResponse({ term: 1, from: "s2", to: "s1", granted: true });
    c.clientRequest("s1", "A");

    // Term 2: s3 wins with {s3, s2}, appends (2, "B") locally only
    c.timeout("s3"); // term 1
    c.timeout("s3"); // term 2
    c.deliverRequestVote({ term: 2, from: "s3", to: "s2", lastLogIdx: 0, lastLogTerm: 0 });
    c.deliverVoteResponse({ term: 2, from: "s2", to: "s3", granted: true });
    c.clientRequest("s3", "B");

    // Term 3: s1 restarts, wins term 3 with {s1, s2}, replicates old-term (1, "A") to s2 (majority!)
    c.restart("s1");
    c.timeout("s1"); // term 2
    c.timeout("s1"); // term 3
    c.deliverRequestVote({ term: 3, from: "s1", to: "s2", lastLogIdx: 1, lastLogTerm: 1 });
    c.deliverVoteResponse({ term: 3, from: "s2", to: "s1", granted: true });
    const ae = c.sendAppendEntries("s1", "s2", 0);
    const aeResp = c.deliverAppendEntries(ae);
    c.deliverAppendResponse(aeResp);

    const commitAfterOldTermMajority = c.advanceCommit("s1");

    // Term 4: s3 restarts, wins term 4 with {s3, s2} (lastLogTerm 2 > 1!)
    c.restart("s3");
    c.timeout("s3"); // term 3
    c.timeout("s3"); // term 4
    c.deliverRequestVote({ term: 4, from: "s3", to: "s2", lastLogIdx: 1, lastLogTerm: 2 });
    c.deliverVoteResponse({ term: 4, from: "s2", to: "s3", granted: true });
    const invAfterS3Elected = c.checkInvariants();

    // s3 appends (4, "C"), replicates [(2,"B"), (4,"C")] to s2, commits index 2
    c.clientRequest("s3", "C");
    const ae2 = c.sendAppendEntries("s3", "s2", 0);
    const ae2Resp = c.deliverAppendEntries(ae2);
    c.deliverAppendResponse(ae2Resp);
    c.advanceCommit("s3");
    const invFinal = c.checkInvariants();

    return { commitAfterOldTermMajority, invAfterS3Elected, invFinal };
  }

  // Verified Raft core: Figure 8 rule holds commitIndex at 0; all invariants hold throughout!
  const safe = runFigure8(false);
  assert.equal(safe.commitAfterOldTermMajority, 0);
  assert.equal(safe.invAfterS3Elected.allOk, true);
  assert.equal(safe.invFinal.allOk, true);
  assert.equal(safe.invFinal.figure8Guarded, true);

  // Fault-injected core (omitting Figure 8 rule): commits (1, "A"), then s3 overwrites it!
  const buggy = runFigure8(true);
  assert.equal(buggy.commitAfterOldTermMajority, 1);
  assert.equal(buggy.invAfterS3Elected.leaderCompleteness, false);
  assert.equal(buggy.invFinal.stateMachineSafety, false);
});

test("7-node cluster & 250-entry unbounded log commit calculation", () => {
  const nodeIds = ["s1", "s2", "s3", "s4", "s5", "s6", "s7"];
  const log: LogEntry[] = Array.from({ length: 250 }, (_, i) =>
    commandEntry(i < 100 ? 1 : 2, `cmd-${i + 1}`),
  );
  // 4 of 7 nodes (quorum!) have reached 210, 3 of 7 have reached 250
  const matchIndices = [250, 250, 250, 210, 120, 80, 0];
  assert.equal(computeCommitIndex(log, matchIndices, nodeIds.length, 2, 0), 210);
  // In term 3, none of the entries are from term 3 -> must NOT advance commitIndex!
  assert.equal(computeCommitIndex(log, matchIndices, nodeIds.length, 3, 0), 0);
});

test("RaftNode Figure 2 Step 5: partial/stale AppendEntries must not commit unverified trailing entries", () => {
  // Normal (uncompacted) case: follower has uncommitted stale entry #2 from term 1
  const follower = new RaftNode({ id: "s2", peers: ["s1", "s3"] });
  driveReady(
    follower,
    follower.stepMessage({
      type: "AppendEntriesReq",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s1",
      to: "s2",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [commandEntry(1, "A"), commandEntry(1, "STALE_UNCOMMITTED")],
      leaderCommit: 1,
    }),
  );
  assert.equal(follower.commitIndex, 1);
  assert.equal(follower.lastApplied, 1);

  // New leader sends a partial RPC covering only index 1 with leaderCommit=2
  const r1 = driveReady(
    follower,
    follower.stepMessage({
      type: "AppendEntriesReq",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 2,
      from: "s3",
      to: "s2",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [commandEntry(1, "A")],
      leaderCommit: 2,
    }),
  );
  assert.equal(follower.commitIndex, 1, "must not commit unverified entry #2");
  assert.equal(r1.applied.length, 0);

  // Compacted (snapshotIndex > 0) case: stale RPC wholly behind snapshotIndex must not commit unverified suffix
  const compactRes = follower.compact(1, "snap-1", 1);
  assert.equal(compactRes.ok, true);
  driveReady(follower, compactRes.ready);
  assert.equal(follower.snapshotIndex, 1);
  assert.equal(follower.log.length, 1); // still holds uncommitted entry #2
  const r2 = driveReady(
    follower,
    follower.stepMessage({
      type: "AppendEntriesReq",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 2,
      from: "s3",
      to: "s2",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [commandEntry(1, "A")],
      leaderCommit: 2,
    }),
  );
  assert.equal(follower.commitIndex, 1, "stale pre-snapshot RPC must not commit unverified suffix entry #2");
  assert.equal(r2.applied.length, 0);
});

test("RaftNode: stale rejected AppendEntriesResp does not regress nextIndex, and equal-matchIdx success repairs nextIndex with snapshots", () => {
  const leader = new RaftNode({ id: "s1", peers: ["s2", "s3"] });
  driveReady(leader, leader.startElection());
  const wonStage1 = leader.stepMessage({
    type: "RequestVoteResp",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s2",
    to: "s1",
    granted: true,
  });
  assert.ok(wonStage1.persist, "leader election no-op must be persisted before send");
  assert.equal(wonStage1.messages.length, 0, "no outbound AppendEntriesReq before confirmPersist()");
  const { released: won } = driveReady(leader, wonStage1);
  assert.equal(leader.role, "leader");
  assert.equal(leader.lastLogIndex(), 1);
  assert.equal(leader.log[0].payload.tag, "noop");
  assert.ok(
    won.messages.every(
      m => m.type === "AppendEntriesReq" && m.prevLogIdx === 0 && m.entries.length === 1 && m.entries[0].payload.tag === "noop",
    ),
  );

  driveReady(leader, leader.propose("c1").ready); // index 2
  driveReady(leader, leader.propose("c2").ready); // index 3
  driveReady(
    leader,
    leader.stepMessage({
      type: "AppendEntriesResp",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s2",
      to: "s1",
      success: true,
      matchIdx: 3,
      conflictTerm: 0,
      conflictIndex: 1,
    }),
  );
  assert.equal(leader.matchIndex.get("s2"), 3);
  assert.equal(leader.nextIndex.get("s2"), 4);
  assert.equal(leader.commitIndex, 3);
  assert.equal(leader.lastApplied, 3);

  // Compact leader through index 3 and append entry #4
  const cRes = leader.compact(3, "snap-3", 3);
  assert.equal(cRes.ok, true);
  driveReady(leader, cRes.ready);
  driveReady(leader, leader.propose("c3").ready); // index 4

  // Delayed/stale rejection from earlier in term 1 must not rewind nextIndex or trigger infinite retries
  const { released: staleReject } = driveReady(
    leader,
    leader.stepMessage({
      type: "AppendEntriesResp",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s2",
      to: "s1",
      success: false,
      matchIdx: 0,
      conflictTerm: 1,
      conflictIndex: 1,
    }),
  );
  assert.equal(leader.nextIndex.get("s2"), 4);
  assert.equal(staleReject.messages.length, 0);

  // Even if nextIndex somehow lagged behind matchIndex + 1, a subsequent equal-matchIdx
  // AppendEntriesResp or InstallSnapshotResp repairs nextIndex to matchIndex + 1!
  leader.nextIndex.set("s2", 2);
  const { released: repairedAe } = driveReady(
    leader,
    leader.stepMessage({
      type: "AppendEntriesResp",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s2",
      to: "s1",
      success: true,
      matchIdx: 3,
      conflictTerm: 0,
      conflictIndex: 1,
    }),
  );
  assert.equal(leader.nextIndex.get("s2"), 4);
  assert.equal(repairedAe.messages.length, 1);
  assert.equal(repairedAe.messages[0].type, "AppendEntriesReq");
  assert.equal(repairedAe.messages[0].prevLogIdx, 3);

  leader.nextIndex.set("s2", 2);
  const { released: repairedSnap } = driveReady(
    leader,
    leader.stepMessage({
      type: "InstallSnapshotResp",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s2",
      to: "s1",
      success: true,
      matchIdx: 3,
    }),
  );
  assert.equal(leader.nextIndex.get("s2"), 4);
  assert.equal(repairedSnap.messages.length, 1);
  assert.equal(repairedSnap.messages[0].type, "AppendEntriesReq");
  assert.equal(repairedSnap.messages[0].prevLogIdx, 3);
});

test("RaftNode §6: joining nodes start non-voting (preventing 3->5 expansion split brain) while answering RequestVote", () => {
  const s4 = new RaftNode({ id: "s4", peers: ["s1", "s2", "s3", "s5"], join: true });
  const s5 = new RaftNode({ id: "s5", peers: ["s1", "s2", "s3", "s4"], initialMembers: [] });

  assert.deepEqual(s4.config.oldMembers, []);
  assert.deepEqual(s5.config.oldMembers, []);

  // Ticking or calling startElection() on a joining node must NEVER start an election!
  for (let i = 0; i < 50; i++) {
    assert.equal(s4.tick().messages.length, 0);
    assert.equal(s5.tick().messages.length, 0);
  }
  assert.equal(s4.startElection().messages.length, 0);
  assert.equal(s4.role, "follower");
  assert.equal(s4.currentTerm, 0);

  // Joining nodes still answer RequestVote RPCs so C_old,new candidates can gather a joint quorum
  const rvStage1 = s4.stepMessage({
    type: "RequestVoteReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 2,
    from: "s2",
    to: "s4",
    lastLogIdx: 1,
    lastLogTerm: 1,
  });
  assert.ok(rvStage1.persist);
  assert.equal(rvStage1.messages.length, 0, "vote grant must wait for confirmPersist()");
  assert.equal(s4.votedFor, "", "confirmed durable.votedFor unchanged before confirmPersist()");
  const { released: rvReady } = driveReady(s4, rvStage1);
  assert.equal(rvReady.messages.length, 1);
  assert.equal(rvReady.messages[0].type, "RequestVoteResp");
  assert.equal(rvReady.messages[0].granted, true);
  assert.equal(s4.votedFor, "s2");
});

test("RaftNode §6: removed leader broadcasts committed C_new before stepping down, and 1-node shrink commits cleanly", () => {
  // Case A: s1 leads {s1, s2, s3} -> {s2, s3, s4}; when C_new commits, s1 broadcasts leaderCommit before stepping down
  const s1 = new RaftNode({ id: "s1", peers: ["s2", "s3"] });
  driveReady(s1, s1.startElection());
  driveReady(
    s1,
    s1.stepMessage({ type: "RequestVoteResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", granted: true }),
  );
  assert.equal(s1.role, "leader");
  driveReady(
    s1,
    s1.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", success: true, matchIdx: 1, conflictTerm: 0, conflictIndex: 1 }),
  );
  assert.equal(s1.commitIndex, 1);

  const cfgProp = s1.proposeConfigChange(["s2", "s3", "s4"]);
  assert.equal(cfgProp.ok, true);
  driveReady(s1, cfgProp.ready);
  driveReady(
    s1,
    s1.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", success: true, matchIdx: 2, conflictTerm: 0, conflictIndex: 1 }),
  );
  driveReady(
    s1,
    s1.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s4", to: "s1", success: true, matchIdx: 2, conflictTerm: 0, conflictIndex: 1 }),
  );
  assert.equal(s1.config.inJoint, false);
  assert.deepEqual(s1.config.oldMembers, ["s2", "s3", "s4"]);
  assert.equal(s1.lastLogIndex(), 3);

  driveReady(
    s1,
    s1.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", success: true, matchIdx: 3, conflictTerm: 0, conflictIndex: 1 }),
  );
  const { released: finalReady } = driveReady(
    s1,
    s1.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s4", to: "s1", success: true, matchIdx: 3, conflictTerm: 0, conflictIndex: 1 }),
  );
  assert.equal(s1.role, "follower");
  assert.equal(s1.commitIndex, 3);
  const aeNotifs = finalReady.messages.filter(m => m.type === "AppendEntriesReq");
  assert.equal(aeNotifs.length, 3);
  assert.ok(aeNotifs.every(m => m.type === "AppendEntriesReq" && m.leaderCommit === 3));

  // Case B: shrinking {s1, s2, s3} -> {s1} commits C_new immediately once C_old,new commits
  const solo = new RaftNode({ id: "s1", peers: ["s2", "s3"] });
  driveReady(solo, solo.startElection());
  driveReady(
    solo,
    solo.stepMessage({ type: "RequestVoteResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", granted: true }),
  );
  driveReady(
    solo,
    solo.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", success: true, matchIdx: 1, conflictTerm: 0, conflictIndex: 1 }),
  );
  const shrink = solo.proposeConfigChange(["s1"]);
  assert.equal(shrink.ok, true);
  driveReady(solo, shrink.ready);
  driveReady(
    solo,
    solo.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", success: true, matchIdx: 2, conflictTerm: 0, conflictIndex: 1 }),
  );
  assert.equal(solo.config.inJoint, false);
  assert.deepEqual(solo.config.oldMembers, ["s1"]);
  assert.equal(solo.commitIndex, 3);
  assert.equal(solo.role, "leader");
});

test("RaftNode §7+§6 (NC-5a): joining node cannot compact into empty-membership snapshot, and duplicate/empty configs are rejected", () => {
  const s4 = new RaftNode({ id: "s4", initialMembers: [] });
  const jointCfg = { oldMembers: ["s1", "s2", "s3"], newMembers: ["s2", "s3", "s4"], inJoint: true };
  const newCfg = { oldMembers: ["s2", "s3", "s4"], newMembers: ["s2", "s3", "s4"], inJoint: false };
  driveReady(
    s4,
    s4.stepMessage({
      type: "AppendEntriesReq",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s1",
      to: "s4",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [
        noopEntry(1),
        commandEntry(1, "k1=v1"),
        configEntry(1, jointCfg),
        configEntry(1, newCfg),
      ],
      leaderCommit: 4,
    }),
  );
  assert.equal(s4.commitIndex, 4);
  assert.equal(s4.lastApplied, 4);

  assert.equal(hasValidMembers(["s1", "s2"]), true);
  assert.equal(hasValidMembers(["s1", "s1"]), false);
  assert.equal(hasValidMembers(["s1", ""]), false);
  assert.equal(hasValidMembers([]), false);
  assert.equal(
    isValidVotingConfig({ oldMembers: ["s1", "s1"], newMembers: ["s1", "s1"], inJoint: false }),
    false,
  );
  assert.equal(hasValidConfigAfterPrefix(s4.snapshotConfig, s4.log, 2), false);
  assert.equal(hasValidConfigAfterPrefix(s4.snapshotConfig, s4.log, 3), true);

  assert.equal(s4.compact(2, "snap-2", 2).ok, false);
  assert.equal(s4.snapshotIndex, 0);

  const okCompact = s4.compact(3, "snap-3", 3);
  assert.equal(okCompact.ok, true);
  driveReady(s4, okCompact.ready);
  assert.equal(s4.snapshotIndex, 3);
  assert.deepEqual(s4.snapshotConfig.oldMembers, ["s1", "s2", "s3"]);
  assert.equal(s4.snapshotConfig.inJoint, true);

  const leader = new RaftNode({ id: "s1", initialMembers: ["s1", "s2", "s3"] });
  driveReady(leader, leader.startElection());
  driveReady(
    leader,
    leader.stepMessage({
      type: "RequestVoteResp",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s2",
      to: "s1",
      granted: true,
    }),
  );
  assert.equal(leader.role, "leader");
  assert.equal(leader.currentTerm, 1);
  assert.equal(leader.votedFor, "s1");

  assert.equal(
    canAcceptSnapshot(1, 9, 0, 0, 5, { oldMembers: ["s1", "s1"], newMembers: ["s1", "s1"], inJoint: false }),
    false,
  );
  const emptySnapMsg: RaftMessage = {
    type: "InstallSnapshotReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 9,
    from: "s4",
    to: "s1",
    lastIncludedIndex: 5,
    lastIncludedTerm: 1,
    data: "{}",
    config: { oldMembers: [], newMembers: [], inJoint: false },
  };
  assert.throws(() => decodeRaftMessage(emptySnapMsg), /Invalid InstallSnapshotReq/);
  const badSnapReady = leader.stepMessage(emptySnapMsg);
  assert.equal(badSnapReady.persist, undefined, "empty-config snapshot must not persist higher term");
  assert.equal(leader.role, "leader", "empty-config snapshot must not demote leader");
  assert.equal(leader.currentTerm, 1, "empty-config snapshot must not bump term");
  assert.equal(leader.votedFor, "s1", "empty-config snapshot must not clear vote");
  assert.equal(leader.leaderId, "s1", "empty-config snapshot must not overwrite leaderId");
  assert.equal(leader.snapshotIndex, 0);
  assert.deepEqual(leader.config.oldMembers, ["s1", "s2", "s3"]);
  assert.equal(badSnapReady.messages.length, 1);
  assert.equal(badSnapReady.messages[0].type, "InstallSnapshotResp");
  assert.equal(badSnapReady.messages[0].success, false);

  const dupSnapMsg: RaftMessage = {
    type: "InstallSnapshotReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 10,
    from: "s4",
    to: "s1",
    lastIncludedIndex: 5,
    lastIncludedTerm: 1,
    data: "{}",
    config: { oldMembers: ["s1", "s1", "s2"], newMembers: ["s1", "s1", "s2"], inJoint: false },
  };
  assert.throws(() => decodeRaftMessage(dupSnapMsg), /Invalid InstallSnapshotReq/);
  const dupSnapReady = leader.stepMessage(dupSnapMsg);
  assert.equal(dupSnapReady.persist, undefined, "duplicate-voter snapshot must not persist higher term");
  assert.equal(leader.role, "leader", "duplicate-voter snapshot must not demote leader");
  assert.equal(leader.currentTerm, 1, "duplicate-voter snapshot must not bump term");
  assert.equal(leader.votedFor, "s1", "duplicate-voter snapshot must not clear vote");
  assert.equal(leader.leaderId, "s1", "duplicate-voter snapshot must not overwrite leaderId");
  assert.equal(leader.snapshotIndex, 0);
  assert.equal(dupSnapReady.messages.length, 1);
  assert.equal(dupSnapReady.messages[0].type, "InstallSnapshotResp");
  assert.equal(dupSnapReady.messages[0].success, false);

  const sparsePeers = ["s2", , "s3"] as unknown as string[];
  const sparseMembers = ["s1", , "s3"] as unknown as string[];
  assert.throws(() => new RaftNode({ id: "", peers: ["s2"] }), /non-empty/);
  assert.throws(() => new RaftNode({ id: "s1", peers: ["s2", ""] }), /non-empty/);
  assert.throws(() => new RaftNode({ id: "s1", peers: sparsePeers }), /non-empty/);
  assert.throws(() => new RaftNode({ id: "s1", initialMembers: ["s1", "s1"] }), /pairwise distinct/);
  assert.throws(() => new RaftNode({ id: "s1", initialMembers: sparseMembers }), /dense array/);

  const sparseSnapMsg: RaftMessage = {
    type: "InstallSnapshotReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 11,
    from: "s4",
    to: "s1",
    lastIncludedIndex: 5,
    lastIncludedTerm: 1,
    data: "{}",
    config: { oldMembers: sparseMembers, newMembers: sparseMembers, inJoint: false },
  };
  assert.throws(() => decodeRaftMessage(sparseSnapMsg), /Invalid InstallSnapshotReq/);
  const sparseSnapReady = leader.stepMessage(sparseSnapMsg);
  assert.equal(sparseSnapReady.persist, undefined, "sparse-member snapshot must not persist higher term");
  assert.equal(leader.role, "leader", "sparse-member snapshot must not demote leader");
  assert.equal(leader.currentTerm, 1, "sparse-member snapshot must not bump term");
  assert.equal(sparseSnapReady.messages.length, 1);
  assert.equal(sparseSnapReady.messages[0].type, "InstallSnapshotResp");
  assert.equal(sparseSnapReady.messages[0].success, false);

  const solo = new RaftNode({ id: "s1", initialMembers: ["s1"] });
  driveReady(solo, solo.startElection());
  assert.equal(solo.proposeConfigChange(["s1", "s1"]).ok, false);
  assert.equal(solo.proposeConfigChange(["s1", ""]).ok, false);
  assert.equal(solo.proposeConfigChange(sparseMembers).ok, false);
});

test("RaftNode §7 (NC-5b): compaction requires explicit capture index and rejects snapshot-to-index mismatch", () => {
  const s1 = new RaftNode({ id: "s1", initialMembers: ["s1"], appendNoOpOnElection: false });
  const kv = new KVStateMachine();
  driveReady(s1, s1.startElection());
  assert.equal(s1.role, "leader");

  const applyEntry = (e: IndexedEntry) => {
    if (e.payload.tag === "command") kv.apply(e.payload.command, e.index);
  };
  driveReady(s1, s1.propose(JSON.stringify({ op: "set", key: "k1", value: "v1" })).ready, applyEntry);
  driveReady(s1, s1.propose(JSON.stringify({ op: "set", key: "k2", value: "v2" })).ready, applyEntry);
  const snapAt2 = kv.snapshot();
  const snapAt2Index = kv.lastAppliedIndex;
  assert.equal(snapAt2Index, 2);

  driveReady(s1, s1.propose(JSON.stringify({ op: "set", key: "k3", value: "v3" })).ready, applyEntry);
  assert.equal(s1.commitIndex, 3);
  assert.equal(s1.lastApplied, 3);

  assert.equal(canCompactLog(0, 3, 3, 2, s1.snapshotConfig, s1.log, 3), false);
  assert.equal(canCompactLog(0, 3, 2, 3, s1.snapshotConfig, s1.log, 3), false);
  assert.equal(canCompactLog(0, 3, 3, 3, s1.snapshotConfig, s1.log, 2), false);
  assert.equal(canCompactLog(0, 3, 3, 2, s1.snapshotConfig, s1.log, 2), true);

  const omittedCaptureIdx = (s1.compact as unknown as (to: number, data: string) => { ok: boolean })(3, snapAt2);
  assert.equal(omittedCaptureIdx.ok, false, "omitting explicit snapshotAppliedIndex must fail closed");
  assert.equal(s1.snapshotIndex, 0);

  const staleAt3 = s1.compact(3, snapAt2, snapAt2Index);
  assert.equal(staleAt3.ok, false);
  assert.equal(s1.snapshotIndex, 0);

  const snapAt3 = kv.snapshot();
  const aheadAt2 = s1.compact(2, snapAt3, 3);
  assert.equal(aheadAt2.ok, false);
  assert.equal(s1.snapshotIndex, 0);

  const c2 = s1.compact(2, snapAt2, snapAt2Index);
  assert.equal(c2.ok, true);
  driveReady(s1, c2.ready);
  assert.equal(s1.snapshotIndex, 2);
  assert.equal(s1.log.length, 1);
  const restarted = new RaftNode({ id: "s1", initialMembers: ["s1"], persisted: s1.persistedSnapshot() });
  const kvRestart = new KVStateMachine();
  assert.equal(restarted.applyStatus, "restore_pending");
  kvRestart.restore(restarted.snapshotData);
  assert.equal(restarted.confirmSnapshotRestored(2), true);
  assert.equal(kvRestart.get("k1"), "v1");
  assert.equal(kvRestart.get("k2"), "v2");
  assert.equal(restarted.log[0].payload.tag, "command");
  if (restarted.log[0].payload.tag === "command") {
    kvRestart.apply(restarted.log[0].payload.command, 3);
  }
  assert.equal(kvRestart.get("k3"), "v3");
});

test("RaftNode large-log recovery & compaction (20,001 entries): O(log n) config lookup and O(1)-stack suffix compaction do not overflow", () => {
  const entries: LogEntry[] = [];
  for (let i = 1; i <= 20001; i++) {
    if (i === 10000) {
      entries.push(configEntry(1, { oldMembers: ["s1", "s2", "s3"], newMembers: ["s1", "s2", "s3"], inJoint: false }));
    } else {
      entries.push(commandEntry(1, `cmd-${i}`));
    }
  }
  const wal: PersistedState = {
    formatVersion: WAL_FORMAT_VERSION,
    currentTerm: 1,
    votedFor: "s1",
    snapshotIndex: 0,
    snapshotTerm: 0,
    snapshotData: "",
    snapshotConfig: { oldMembers: ["s1"], newMembers: ["s1"], inJoint: false },
    log: entries,
  };

  const decoded = decodePersistedState(wal);
  const node = new RaftNode({ id: "s1", initialMembers: ["s1"], persisted: decoded });
  assert.equal(node.lastLogIndex(), 20001);
  assert.deepEqual(node.config.oldMembers, ["s1", "s2", "s3"]);
  assert.equal(node.lastConfigIndex, 10000);

  driveReady(
    node,
    node.stepMessage({
      type: "AppendEntriesReq",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s2",
      to: "s1",
      prevLogIdx: 20001,
      prevLogTerm: 1,
      entries: [],
      leaderCommit: 20001,
    }),
  );
  assert.equal(node.commitIndex, 20001);
  assert.equal(node.lastApplied, 20001);

  const partial = node.compact(1, "snap-1", 1);
  assert.equal(partial.ok, true);
  driveReady(node, partial.ready);
  assert.equal(node.snapshotIndex, 1);
  assert.equal(node.log.length, 20000);

  const full = node.compact(20001, "snap-20001", 20001);
  assert.equal(full.ok, true);
  driveReady(node, full.ready);
  assert.equal(node.snapshotIndex, 20001);
  assert.equal(node.log.length, 0);
  assert.deepEqual(node.snapshotConfig.oldMembers, ["s1", "s2", "s3"]);
});

test("RaftNode & verified core: valid non-joint config with empty newMembers satisfies preconditions across WAL recovery, election, and commit", () => {
  const nonJointEmptyNew = { oldMembers: ["s1", "s2", "s3"], newMembers: [] as string[], inJoint: false };
  assert.equal(isValidVotingConfig(nonJointEmptyNew), true);
  assert.equal(isJointQuorum(2, 3, 0, 0, false), true);
  assert.equal(computeJointCommitIndex([commandEntry(1, "A")], [1, 1, 0], 3, [], 0, false, 1, 0), 1);

  const wal: PersistedState = {
    formatVersion: WAL_FORMAT_VERSION,
    currentTerm: 1,
    votedFor: "",
    snapshotIndex: 0,
    snapshotTerm: 0,
    snapshotData: "",
    snapshotConfig: nonJointEmptyNew,
    log: [],
  };
  const s1 = new RaftNode({ id: "s1", initialMembers: ["s1", "s2", "s3"], persisted: decodePersistedState(wal) });
  assert.deepEqual(s1.config.newMembers, []);
  driveReady(s1, s1.startElection());
  driveReady(
    s1,
    s1.stepMessage({
      type: "RequestVoteResp",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 2,
      from: "s2",
      to: "s1",
      granted: true,
    }),
  );
  assert.equal(s1.role, "leader");
  const prop = s1.propose("after-nonjoint-recovery");
  assert.equal(prop.ok, true);
  driveReady(s1, prop.ready);
  driveReady(
    s1,
    s1.stepMessage({
      type: "AppendEntriesResp",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 2,
      from: "s2",
      to: "s1",
      success: true,
      matchIdx: prop.index!,
      conflictTerm: 0,
      conflictIndex: 1,
    }),
  );
  assert.equal(s1.commitIndex, prop.index);
});

test("RaftNode §5+§6: application commands matching legacy internal prefixes never collide with internal entries", () => {
  const s1 = new RaftNode({ id: "s1", initialMembers: ["s1"] });
  driveReady(s1, s1.startElection());
  assert.equal(s1.role, "leader");

  const spoofNoop = s1.propose("__raft_noop__");
  assert.equal(spoofNoop.ok, true);
  const { applied: a1 } = driveReady(s1, spoofNoop.ready);
  assert.equal(a1.length, 1);
  assert.deepEqual(a1[0].payload, { tag: "command", command: "__raft_noop__" });

  const spoofCfg = s1.propose('__raft_cfg__:{"oldMembers":["evil"],"newMembers":["evil"],"inJoint":false}');
  assert.equal(spoofCfg.ok, true);
  const { applied: a2 } = driveReady(s1, spoofCfg.ready);
  assert.equal(a2.length, 1);
  assert.deepEqual(a2[0].payload, {
    tag: "command",
    command: '__raft_cfg__:{"oldMembers":["evil"],"newMembers":["evil"],"inJoint":false}',
  });
  assert.deepEqual(s1.config.oldMembers, ["s1"], "spoofed config string must not alter membership");
});

test("RaftNode WAL & codec safety (NC-1a): rejects unversioned, v2 legacy, malformed, and duplicate-member WALs; round-trips v3 WALs", () => {
  const legacyUnversionedWal = {
    currentTerm: 2,
    votedFor: "s1",
    snapshotIndex: 0,
    snapshotTerm: 0,
    snapshotData: "",
    snapshotConfig: { oldMembers: ["s1", "s2", "s3"], newMembers: ["s1", "s2", "s3"], inJoint: false },
    log: [
      { term: 1, command: "__raft_noop__" },
      { term: 1, command: '__raft_cfg__:{"oldMembers":["s1","s2","s3"],"newMembers":["s2","s3","s4"],"inJoint":true}' },
    ],
  };

  assert.throws(
    () => decodePersistedState(legacyUnversionedWal),
    /Unsupported Raft WAL formatVersion/,
  );
  assert.throws(
    () => new RaftNode({ id: "s1", initialMembers: ["s1", "s2", "s3"], persisted: legacyUnversionedWal as unknown as PersistedState }),
    /Unsupported Raft WAL formatVersion/,
  );

  // Prior v2 WAL (flat { term, command, kind }) is also explicitly rejected by v3 codec
  const legacyV2Wal = {
    formatVersion: 2,
    currentTerm: 1,
    votedFor: "s1",
    snapshotIndex: 0,
    snapshotTerm: 0,
    snapshotData: "",
    snapshotConfig: { oldMembers: ["s1"], newMembers: ["s1"], inJoint: false },
    log: [{ term: 1, command: "k=v", kind: "command" }],
  };
  assert.throws(() => decodePersistedState(legacyV2Wal), /Unsupported Raft WAL formatVersion \(2\)/);

  // v3 WAL with untagged/flat entry missing structured payload -> rejected
  const missingPayloadWal = {
    formatVersion: WAL_FORMAT_VERSION,
    currentTerm: 1,
    votedFor: "s1",
    snapshotIndex: 0,
    snapshotTerm: 0,
    snapshotData: "",
    snapshotConfig: { oldMembers: ["s1"], newMembers: ["s1"], inJoint: false },
    log: [{ term: 1, command: "untagged" }],
  };
  assert.throws(() => decodePersistedState(missingPayloadWal), /Unsupported or corrupt persisted Raft log entry/);

  // v3 WAL with duplicate members in snapshotConfig or config log entry -> rejected
  const dupSnapshotCfgWal = {
    formatVersion: WAL_FORMAT_VERSION,
    currentTerm: 1,
    votedFor: "s1",
    snapshotIndex: 1,
    snapshotTerm: 1,
    snapshotData: "{}",
    snapshotConfig: { oldMembers: ["s1", "s1"], newMembers: ["s1", "s1"], inJoint: false },
    log: [],
  };
  assert.throws(() => decodePersistedState(dupSnapshotCfgWal), /compacted snapshotConfig must be a valid unique voting configuration/);

  const dupEntryCfgWal = {
    formatVersion: WAL_FORMAT_VERSION,
    currentTerm: 1,
    votedFor: "s1",
    snapshotIndex: 0,
    snapshotTerm: 0,
    snapshotData: "",
    snapshotConfig: { oldMembers: ["s1"], newMembers: ["s1"], inJoint: false },
    log: [
      {
        term: 1,
        payload: { tag: "config", oldMembers: ["s1", "s1"], newMembers: ["s1", "s1"], inJoint: false },
      },
    ],
  };
  assert.throws(() => decodePersistedState(dupEntryCfgWal), /Unsupported or corrupt persisted Raft log entry/);

  // Valid v3 WAL round-trip preserves structured EntryPayload (including reserved-looking application strings)
  const s1 = new RaftNode({ id: "s1", initialMembers: ["s1"] });
  driveReady(s1, s1.startElection());
  driveReady(s1, s1.propose("__raft_noop__").ready);
  driveReady(s1, s1.propose('__raft_cfg__:{"oldMembers":["evil"],"newMembers":["evil"],"inJoint":false}').ready);
  const snap = s1.persistedSnapshot();
  assert.equal(snap.formatVersion, WAL_FORMAT_VERSION);
  assert.deepEqual(
    snap.log.map(e => e.payload.tag),
    ["noop", "command", "command"],
  );
  const decoded = decodePersistedState(JSON.parse(JSON.stringify(snap)));
  const reloaded = new RaftNode({ id: "s1", initialMembers: ["s1"], persisted: decoded });
  assert.deepEqual(reloaded.config.oldMembers, ["s1"]);
  assert.equal(reloaded.log.length, 3);
  assert.equal(reloaded.log[0].payload.tag, "noop");
  assert.deepEqual(reloaded.log[1].payload, { tag: "command", command: "__raft_noop__" });
  assert.equal(reloaded.log[2].payload.tag, "command");
});

test("RaftNode §6 CheckQuorum: leader without quorum steps down so asymmetric (A->B, B<->C) and symmetric 5-node majorities elect cleanly", () => {
  function runFilteredSimulation(
    ids: string[],
    canDeliver: (from: string, to: string) => boolean,
    rngSeeds: number[],
    maxTicks: number,
  ): { nodes: Map<string, RaftNode>; rejectedVotes: number } {
    const nodes = new Map<string, RaftNode>();
    ids.forEach((id, i) => {
      let state = rngSeeds[i];
      const rng = () => {
        state = (state * 1664525 + 1013904223) >>> 0;
        return state / 0x100000000;
      };
      nodes.set(
        id,
        new RaftNode({
          id,
          initialMembers: ids,
          electionTimeoutMin: 6,
          electionTimeoutMax: 12,
          heartbeatInterval: 2,
          rng,
        }),
      );
    });

    // Elect node A in term 1 on a fully connected network first.
    const deliverAll = (queue: RaftMessage[], filter?: (from: string, to: string) => boolean) => {
      let rejected = 0;
      while (queue.length > 0) {
        const msg = queue.shift()!;
        if (filter && !filter(msg.from, msg.to)) continue;
        const target = nodes.get(msg.to)!;
        const { released } = driveReady(target, target.stepMessage(msg));
        if (msg.type === "RequestVoteReq" && released.messages[0]?.type === "RequestVoteResp" && !released.messages[0].granted) {
          rejected += 1;
        }
        queue.push(...released.messages);
      }
      return rejected;
    };

    const nodeA = nodes.get("A")!;
    const initQ = [...driveReady(nodeA, nodeA.startElection()).released.messages];
    deliverAll(initQ);
    assert.equal(nodes.get("A")!.role, "leader");
    assert.equal(nodes.get("A")!.currentTerm, 1);

    // Run under partition filter
    let rejectedVotes = 0;
    for (let tick = 0; tick < maxTicks; tick++) {
      const q: RaftMessage[] = [];
      for (const n of nodes.values()) {
        q.push(...driveReady(n, n.tick()).released.messages);
      }
      rejectedVotes += deliverAll(q, canDeliver);
    }
    return { nodes, rejectedVotes };
  }

  // Case 1: 3-node asymmetric partition (A->B one-way, B<->C symmetric)
  const asym = runFilteredSimulation(
    ["A", "B", "C"],
    (from, to) => (from === "A" && to === "B") || (from === "B" && to === "C") || (from === "C" && to === "B"),
    [11, 29, 47],
    100,
  );
  assert.notEqual(asym.nodes.get("A")!.role, "leader", "minority leader A must step down via CheckQuorum");
  const asymLeaders = ["B", "C"].filter(id => asym.nodes.get(id)!.role === "leader");
  assert.equal(asymLeaders.length, 1, "connected majority {B, C} must elect a new leader");
  assert.ok(asym.nodes.get(asymLeaders[0])!.currentTerm >= 2);

  // Case 2: 5-node symmetric partial partition (A<->B, B<->C<->D; A isolated from C,D,E; E isolated)
  const symEdges = new Set(["A:B", "B:A", "B:C", "C:B", "B:D", "D:B", "C:D", "D:C"]);
  const sym = runFilteredSimulation(
    ["A", "B", "C", "D", "E"],
    (from, to) => symEdges.has(`${from}:${to}`),
    [13, 31, 53, 71, 97],
    140,
  );
  assert.notEqual(sym.nodes.get("A")!.role, "leader", "5-node minority leader A (only A<->B) must step down via CheckQuorum");
  const symLeaders = ["B", "C", "D"].filter(id => sym.nodes.get(id)!.role === "leader");
  assert.equal(symLeaders.length, 1, "connected 3-of-5 majority {B, C, D} must elect a new leader");
  const newLeader = sym.nodes.get(symLeaders[0])!;
  assert.ok(newLeader.currentTerm >= 2);
  // Verify the newly elected majority leader can commit a client command cleanly.
  const prop = newLeader.propose("after-partition");
  assert.equal(prop.ok, true);
  const q: RaftMessage[] = [...driveReady(newLeader, prop.ready).released.messages];
  while (q.length > 0) {
    const m = q.shift()!;
    if (!symEdges.has(`${m.from}:${m.to}`)) continue;
    const target = sym.nodes.get(m.to)!;
    q.push(...driveReady(target, target.stepMessage(m)).released.messages);
  }
  assert.equal(newLeader.commitIndex, prop.index, "{B, C, D} leader must commit new writes after CheckQuorum failover");
});

test("mutation CI gate (scripts/mutate.mjs) enforces killed clauses and fails on regressions or new errors", async () => {
  const mutateUrl = new URL("../scripts/mutate.mjs", import.meta.url).href;
  const { MUTATION_SUITES, verifyMutationReport } = (await import(mutateUrl)) as {
    MUTATION_SUITES: Record<string, { expected: { killed: string[]; allowedSurvived: string[]; allowedEmitError: string[]; allowedTypecheckError: string[] } }>;
    verifyMutationReport: (suiteName: string, report: unknown, expected: unknown) => string[];
  };

  const membership = MUTATION_SUITES.membership;
  const makeGoodReport = () => ({
    baselineOk: true,
    summary: { total: 5, killed: 4, survived: 1, emitError: 0, typecheckError: 0, runtimeError: 0 },
    results: [
      ...membership.expected.killed.map(label => ({ clauseLabel: label, status: "killed" })),
      ...membership.expected.allowedSurvived.map(label => ({ clauseLabel: label, status: "survived" })),
    ],
  });

  assert.deepEqual(verifyMutationReport("membership", makeGoodReport(), membership.expected), []);

  // Previously killed mutant now survives -> MUST fail
  const regressed = makeGoodReport();
  regressed.results[0].status = "survived";
  const regressedFails = verifyMutationReport("membership", regressed, membership.expected);
  assert.ok(regressedFails.some(m => m.includes("previously killed clause") && m.includes("isJointQuorum[0.0]")));

  // New runtime-error -> MUST fail
  const withRuntimeErr = makeGoodReport();
  withRuntimeErr.results.push({ clauseLabel: "extra[0]", status: "runtime-error" });
  const rtFails = verifyMutationReport("membership", withRuntimeErr, membership.expected);
  assert.ok(rtFails.some(m => m.includes("runtime-error")));

  // New unexpected typecheck-error -> MUST fail
  const withTcErr = makeGoodReport();
  withTcErr.results[1].status = "typecheck-error";
  const tcFails = verifyMutationReport("membership", withTcErr, membership.expected);
  assert.ok(tcFails.some(m => m.includes("typecheck-error")));

  // Missing expected clause -> MUST fail
  const missingClause = makeGoodReport();
  missingClause.results.shift();
  const missingFails = verifyMutationReport("membership", missingClause, membership.expected);
  assert.ok(missingFails.some(m => m.includes("missing from mutation report")));
});

test("KVStateMachine snapshot/restore and entries() preserve __proto__ and prototype-named keys", () => {
  const kv = new KVStateMachine();
  kv.apply(JSON.stringify({ op: "set", key: "__proto__", value: "safe-proto-val" }), 1);
  kv.apply(JSON.stringify({ op: "set", key: "constructor", value: "safe-ctor-val" }), 2);
  kv.apply(JSON.stringify({ op: "set", key: "toString", value: "safe-str-val" }), 3);
  kv.apply(JSON.stringify({ op: "set", key: "normal", value: "ok" }), 4);

  const entriesObj = kv.entries();
  assert.equal(Object.getPrototypeOf(entriesObj), Object.prototype);
  assert.equal(Object.prototype.hasOwnProperty.call(entriesObj, "__proto__"), true);
  assert.equal(Object.entries(entriesObj).find(([k]) => k === "__proto__")?.[1], "safe-proto-val");

  const snap = kv.snapshot();
  const restored = new KVStateMachine();
  restored.restore(snap);
  assert.equal(restored.get("__proto__"), "safe-proto-val");
  assert.equal(restored.get("constructor"), "safe-ctor-val");
  assert.equal(restored.get("toString"), "safe-str-val");
  assert.equal(restored.get("normal"), "ok");
  assert.equal(restored.lastAppliedIndex, 4);
});

test("RaftNode & wire codec (NC-1a): rejects wrong-version, untagged, and duplicate-member RPCs fail-closed", () => {
  const joiner = new RaftNode({ id: "s4", initialMembers: [] });

  // 1. Legacy unversioned / untagged AppendEntriesReq (pre-v2 protocol)
  const legacyRpc = {
    type: "AppendEntriesReq",
    term: 1,
    from: "s1",
    to: "s4",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [
      { term: 1, command: "__raft_noop__" },
      {
        term: 1,
        command: '__raft_cfg__:{"oldMembers":["s1","s2","s3"],"newMembers":["s4","s5","s6"],"inJoint":true}',
      },
    ],
    leaderCommit: 2,
  } as unknown as RaftMessage;

  assert.throws(() => decodeRaftMessage(legacyRpc), /protocolVersion/);
  const ready = joiner.stepMessage(legacyRpc);
  assert.equal(ready.persist, undefined, "incompatible RPC must not persist mutated state");
  assert.equal(ready.committedEntries.length, 0);
  assert.equal(joiner.currentTerm, 0, "incompatible RPC must not advance term");
  assert.equal(joiner.leaderId, null, "incompatible RPC must not set leaderId");
  assert.equal(joiner.log.length, 0, "incompatible RPC must not append untagged entries");
  assert.deepEqual(joiner.config.oldMembers, []);
  assert.equal(ready.messages.length, 1);
  assert.equal(ready.messages[0].type, "AppendEntriesResp");
  assert.equal(ready.messages[0].success, false);

  // 2. Right protocolVersion, but malformed untagged entries
  const untaggedV2 = {
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s4",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [{ term: 1, command: "legacy-flat", kind: "command" }],
    leaderCommit: 1,
  } as unknown as RaftMessage;
  assert.throws(() => decodeRaftMessage(untaggedV2), /valid semantic LogEntry/);
  const r2 = joiner.stepMessage(untaggedV2);
  assert.equal(r2.persist, undefined);
  assert.equal(joiner.log.length, 0);
  assert.equal(r2.messages.length, 1);
  assert.equal(r2.messages[0].type, "AppendEntriesResp");
  assert.equal(r2.messages[0].success, false);

  // 3. Right protocolVersion, but config entry carries duplicate voters
  const dupConfigRpc = {
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s4",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [
      {
        term: 1,
        payload: { tag: "config", oldMembers: ["s1", "s1"], newMembers: ["s1", "s1"], inJoint: false },
      },
    ],
    leaderCommit: 1,
  } as unknown as RaftMessage;
  assert.throws(() => decodeRaftMessage(dupConfigRpc), /valid semantic LogEntry/);
  const r3 = joiner.stepMessage(dupConfigRpc);
  assert.equal(r3.persist, undefined);
  assert.equal(joiner.log.length, 0);
  assert.equal(r3.messages.length, 1);
  assert.equal(r3.messages[0].type, "AppendEntriesResp");
  assert.equal(r3.messages[0].success, false);
});

test("RaftNode §9.6 Pre-Vote prevents asymmetric election starvation when incoming traffic to A is dropped", () => {
  const makeRng = (seed: number) => {
    let s = seed >>> 0;
    return () => {
      s = (s * 1664525 + 1013904223) >>> 0;
      return s / 0x100000000;
    };
  };

  // Match the exact adversarial timeouts: A has short 3-4 tick timeout, B & C have 6-12 ticks.
  const nodes = new Map<string, RaftNode>([
    [
      "A",
      new RaftNode({
        id: "A",
        initialMembers: ["A", "B", "C"],
        electionTimeoutMin: 3,
        electionTimeoutMax: 4,
        heartbeatInterval: 2,
        rng: makeRng(7),
      }),
    ],
    [
      "B",
      new RaftNode({
        id: "B",
        initialMembers: ["A", "B", "C"],
        electionTimeoutMin: 6,
        electionTimeoutMax: 12,
        heartbeatInterval: 2,
        rng: makeRng(19),
      }),
    ],
    [
      "C",
      new RaftNode({
        id: "C",
        initialMembers: ["A", "B", "C"],
        electionTimeoutMin: 6,
        electionTimeoutMax: 12,
        heartbeatInterval: 2,
        rng: makeRng(43),
      }),
    ],
  ]);

  let realVoteGrantsToA = 0;
  let leaderElectedTick = -1;
  let termAtTick50 = -1;

  for (let tick = 1; tick <= 500; tick++) {
    const q: RaftMessage[] = [];
    for (const n of nodes.values()) {
      q.push(...driveReady(n, n.tick()).released.messages);
    }
    while (q.length > 0) {
      const m = q.shift()!;
      // Drop ALL incoming traffic to A; A->B, A->C, and B<->C remain healthy.
      if (m.to === "A") continue;
      const target = nodes.get(m.to)!;
      const { released } = driveReady(target, target.stepMessage(m));
      if (
        m.type === "RequestVoteReq" &&
        m.from === "A" &&
        released.messages[0]?.type === "RequestVoteResp" &&
        released.messages[0].granted
      ) {
        realVoteGrantsToA += 1;
      }
      q.push(...released.messages);
    }
    if (leaderElectedTick < 0 && ["B", "C"].some(id => nodes.get(id)!.role === "leader")) {
      leaderElectedTick = tick;
    }
    if (tick === 50) {
      const l = ["B", "C"].find(id => nodes.get(id)!.role === "leader");
      assert.ok(l, "expected {B,C} to already have a leader by tick 50");
      termAtTick50 = nodes.get(l)!.currentTerm;
    }
  }

  assert.equal(realVoteGrantsToA, 0, "A must never win Pre-Vote or obtain real vote grants when incoming links are dead");
  assert.equal(nodes.get("A")!.currentTerm, 0, "isolated A must not inflate its term under Pre-Vote");
  assert.ok(leaderElectedTick > 0 && leaderElectedTick < 40, `expected {B,C} to elect a leader quickly, got tick ${leaderElectedTick}`);
  const leaders = ["B", "C"].filter(id => nodes.get(id)!.role === "leader");
  assert.equal(leaders.length, 1, "{B,C} must maintain a stable leader");
  assert.equal(
    nodes.get(leaders[0])!.currentTerm,
    termAtTick50,
    "{B,C} leader term must remain completely stable from tick 50 to tick 500 with zero disruption from A",
  );
});

// ── Milestone 3: Three-Stage DurabilityGate & Effect Authorization ───────────

test("DurabilityGate (NC-3): awaiting_persist and halted emit zero effects and leave confirmed durable untouched", () => {
  const s2 = new RaftNode({ id: "s2", initialMembers: ["s1", "s2", "s3"] });

  // 1. AppendEntriesReq mutates durable state -> enters awaiting_persist with ZERO messages/effects!
  const aeReq: RaftMessage = {
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [commandEntry(1, "A")],
    leaderCommit: 1,
  };
  const aeStage1 = s2.stepMessage(aeReq);
  assert.ok(aeStage1.persist, "durable append must return persist payload");
  assert.equal(s2.gatePhase, "awaiting_persist");
  assert.equal(aeStage1.messages.length, 0, "NC-3: zero AppendEntriesResp before confirmPersist()");
  assert.equal(aeStage1.committedEntries.length, 0);
  assert.equal(s2.currentTerm, 0, "confirmed durable.currentTerm must stay 0 before confirmPersist()");
  assert.equal(s2.log.length, 0, "confirmed durable.log must stay empty before confirmPersist()");
  assert.equal(s2.commitIndex, 0, "commitIndex must stay 0 before confirmPersist()");
  assert.equal(s2.nextEntryToApply(), null, "Stage 3 apply blocked while awaiting_persist");

  // Verified predicates directly reject EVERY outbound ack / Stage 3 effect while awaiting_persist
  const pendingDurable = {
    currentTerm: aeStage1.persist.currentTerm,
    votedFor: aeStage1.persist.votedFor,
    snapshotIndex: aeStage1.persist.snapshotIndex,
    snapshotTerm: aeStage1.persist.snapshotTerm,
    snapshotData: aeStage1.persist.snapshotData,
    snapshotConfig: aeStage1.persist.snapshotConfig,
    log: aeStage1.persist.log,
  };
  assert.equal(
    canSendAppendResponse("awaiting_persist", pendingDurable, 0, 0, aeReq.entries, 1, true, 1),
    false,
    "NC-3: canSendAppendResponse must reject awaiting_persist",
  );
  assert.equal(
    canSendVoteResponse("awaiting_persist", { ...pendingDurable, votedFor: "s1" }, 1, "s1", true),
    false,
    "NC-3: canSendVoteResponse must reject awaiting_persist",
  );
  assert.equal(
    canSendInstallSnapshotResponse(
      "awaiting_persist",
      { ...pendingDurable, snapshotIndex: 1 },
      1,
      1,
      pendingDurable.snapshotConfig,
      1,
      true,
      1,
    ),
    false,
  );
  assert.equal(canApplyNextEntry("awaiting_persist", "synced", 0, 1, 0, 1), false);
  assert.equal(canRestoreSnapshot("awaiting_persist", "restore_pending", 1, 0, 1), false);
  assert.equal(canCompleteClientProposal("awaiting_persist", "synced", 0, 1, 0, 1, 1, "A", commandEntry(1, "A")), false);
  assert.equal(canCompactUnderGate("awaiting_persist", "synced", pendingDurable, 1, 1, 1, 1), false);

  // Any concurrent RPC/tick/propose/compact while awaiting_persist emits zero effects and keeps state untouched
  const concurrentAe = s2.stepMessage(aeReq);
  assert.equal(concurrentAe.persist, undefined);
  assert.equal(concurrentAe.messages.length, 0);
  const concurrentTick = s2.tick();
  assert.equal(concurrentTick.persist, undefined);
  assert.equal(concurrentTick.messages.length, 0);
  assert.equal(s2.compact(1, "snap", 1).ok, false);

  // 2. failPersist() latches halted permanently: zero effects, confirmPersist() is a no-op, local reads blocked!
  s2.failPersist();
  assert.equal(s2.gatePhase, "halted");
  assert.equal(s2.canReadLocalState(), false, "halted node must block local reads");
  assert.equal(canExposeLocalRead("halted", "synced"), false);
  assert.equal(s2.currentTerm, 0, "confirmed durable must remain at preDurable after failPersist()");
  assert.equal(s2.log.length, 0);

  const afterFailConfirm = s2.confirmPersist();
  assert.equal(afterFailConfirm.messages.length, 0);
  assert.equal(s2.gatePhase, "halted");

  // Retransmitted AppendEntriesReq or RequestVoteReq after failPersist() MUST emit zero responses!
  const retransmitted = s2.stepMessage(aeReq);
  assert.equal(retransmitted.persist, undefined);
  assert.equal(retransmitted.messages.length, 0, "NC-3: retransmitted AE after failPersist() must emit zero responses");
  const rvAfterHalt = s2.stepMessage({
    type: "RequestVoteReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 2,
    from: "s3",
    to: "s2",
    lastLogIdx: 0,
    lastLogTerm: 0,
  });
  assert.equal(rvAfterHalt.persist, undefined);
  assert.equal(rvAfterHalt.messages.length, 0, "NC-3: RequestVote after failPersist() must emit zero responses");
  assert.equal(canSendAppendResponse("halted", pendingDurable, 0, 0, aeReq.entries, 1, true, 1), false);
  assert.equal(canSendVoteResponse("halted", { ...pendingDurable, votedFor: "s1" }, 1, "s1", true), false);
});

test("DurabilityGate Path 2A: same-term commit-advancing heartbeat releases ack & Stage 3 apply immediately without persistence", () => {
  const follower = new RaftNode({ id: "s2", initialMembers: ["s1", "s2", "s3"] });

  // Path 2B: replicate [A, B] with leaderCommit = 1
  const r1 = follower.stepMessage({
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [commandEntry(1, "A"), commandEntry(1, "B")],
    leaderCommit: 1,
  });
  assert.ok(r1.persist);
  const { applied: a1 } = driveReady(follower, r1);
  assert.equal(a1.length, 1);
  assert.equal(follower.commitIndex, 1);
  assert.equal(follower.lastApplied, 1);
  assert.equal(follower.gatePhase, "ready");

  // Path 2A: same-term heartbeat advances leaderCommit 1 -> 2 with ZERO durable mutation!
  const hbReady = follower.stepMessage({
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s2",
    prevLogIdx: 2,
    prevLogTerm: 1,
    entries: [],
    leaderCommit: 2,
  });
  assert.equal(hbReady.persist, undefined, "Path 2A heartbeat must not request persistence");
  assert.equal(follower.gatePhase, "ready", "Path 2A must never enter awaiting_persist");
  assert.equal(hbReady.messages.length, 1, "Path 2A must immediately release AppendEntriesResp");
  assert.equal(hbReady.messages[0].type, "AppendEntriesResp");
  assert.equal(hbReady.messages[0].success, true);
  assert.equal(hbReady.messages[0].matchIdx, 2);
  assert.equal(follower.commitIndex, 2);
  assert.equal(follower.lastApplied, 1, "Stage 2A must not advance lastApplied before Stage 3");

  // Stage 3 immediately exposes entry #2 ("B")
  const next = follower.nextEntryToApply();
  assert.ok(next !== null);
  assert.equal(next.index, 2);
  assert.deepEqual(next.payload, { tag: "command", command: "B" });
  assert.equal(follower.confirmApplied(2), true);
  assert.equal(follower.lastApplied, 2);
  assert.equal(follower.nextEntryToApply(), null);
});

test("DurabilityGate Stage 3A: InstallSnapshot & WAL reload enter restore_pending, blocking apply/compaction/reads until confirmSnapshotRestored", () => {
  const genesis = { oldMembers: ["s1", "s2", "s3"], newMembers: ["s1", "s2", "s3"], inJoint: false };
  const s2 = new RaftNode({ id: "s2", initialMembers: ["s1", "s2", "s3"] });

  const snapStage1 = s2.stepMessage({
    type: "InstallSnapshotReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s2",
    lastIncludedIndex: 4,
    lastIncludedTerm: 1,
    data: '{"k":"v"}',
    config: genesis,
  });
  assert.ok(snapStage1.persist);
  assert.equal(s2.gatePhase, "awaiting_persist");
  assert.equal(snapStage1.messages.length, 0);
  assert.equal(snapStage1.installedSnapshot, undefined);

  const snapReleased = s2.confirmPersist();
  assert.equal(s2.gatePhase, "ready");
  assert.equal(s2.applyStatus, "restore_pending", "confirmPersist() on InstallSnapshot must enter restore_pending");
  assert.equal(s2.snapshotIndex, 4);
  assert.equal(s2.commitIndex, 4);
  assert.equal(s2.lastApplied, 0, "lastApplied must stay 0 until confirmSnapshotRestored()");
  assert.equal(s2.canReadLocalState(), false, "local reads blocked while restore_pending");
  assert.equal(s2.nextEntryToApply(), null, "Stage 3B apply blocked while restore_pending");
  assert.equal(s2.compact(4, '{"k":"v"}', 4).ok, false, "compaction blocked while restore_pending");
  assert.ok(snapReleased.installedSnapshot);
  assert.equal(snapReleased.installedSnapshot.index, 4);
  assert.equal(snapReleased.messages.length, 1);
  assert.equal(snapReleased.messages[0].type, "InstallSnapshotResp");
  assert.equal(snapReleased.messages[0].success, true);
  assert.equal(snapReleased.messages[0].matchIdx, 4);

  // Even if committed suffix entry #5 arrives before restore finishes, apply & reads stay blocked!
  const ae5 = s2.stepMessage({
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s2",
    prevLogIdx: 4,
    prevLogTerm: 1,
    entries: [commandEntry(1, "after-snap")],
    leaderCommit: 5,
  });
  assert.ok(ae5.persist);
  s2.confirmPersist();
  assert.equal(s2.commitIndex, 5);
  assert.equal(s2.applyStatus, "restore_pending");
  assert.equal(s2.nextEntryToApply(), null, "must NOT apply #5 before restoring snapshot@4");
  assert.equal(s2.canReadLocalState(), false);

  // Wrong index rejected; exact snapshotIndex transitions restore_pending -> synced and unlocks #5!
  assert.equal(s2.confirmSnapshotRestored(3), false);
  assert.equal(s2.confirmSnapshotRestored(5), false);
  assert.equal(s2.confirmSnapshotRestored(4), true);
  assert.equal(s2.applyStatus, "synced");
  assert.equal(s2.lastApplied, 4);
  assert.equal(s2.canReadLocalState(), true);

  const entry5 = s2.nextEntryToApply();
  assert.ok(entry5 !== null);
  assert.equal(entry5.index, 5);
  assert.deepEqual(entry5.payload, { tag: "command", command: "after-snap" });
  assert.equal(s2.confirmApplied(5), true);
  assert.equal(s2.lastApplied, 5);
  assert.equal(s2.compact(5, '{"k":"v2"}', 5).ok, true);
});

test("DurabilityGate Stage 2 auth: rejects divergent equal-length AppendEntriesResp & authorizes delayed InstallSnapshotResp over committed log", () => {
  const s2 = new RaftNode({ id: "s2", initialMembers: ["s1", "s2", "s3"] });
  driveReady(
    s2,
    s2.stepMessage({
      type: "AppendEntriesReq",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s1",
      to: "s2",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [commandEntry(1, "A"), commandEntry(1, "B"), commandEntry(1, "C")],
      leaderCommit: 3,
    }),
  );

  // 1. Divergent equal-length / same-term log MUST fail verified canSendAppendResponse!
  const durable = s2.durableState();
  const exactReq = [commandEntry(1, "A"), commandEntry(1, "B"), commandEntry(1, "C")];
  const divergentCmdReq = [commandEntry(1, "A"), commandEntry(1, "TAMPERED"), commandEntry(1, "C")];
  const divergentKindReq = [commandEntry(1, "A"), noopEntry(1), commandEntry(1, "C")];
  assert.equal(canSendAppendResponse("ready", durable, 0, 0, exactReq, 1, true, 3), true);
  assert.equal(
    canSendAppendResponse("ready", durable, 0, 0, divergentCmdReq, 1, true, 3),
    false,
    "equal-length divergent command must NOT be authorized for success AppendEntriesResp",
  );
  assert.equal(
    canSendAppendResponse("ready", durable, 0, 0, divergentKindReq, 1, true, 3),
    false,
    "equal-length Command->NoOp substitution must NOT be authorized for success AppendEntriesResp",
  );

  // And RaftNode itself rejects a same-term payload-divergent AppendEntriesReq fail-closed!
  const badAe = s2.stepMessage({
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: divergentKindReq,
    leaderCommit: 3,
  });
  assert.equal(badAe.persist, undefined);
  assert.equal(badAe.messages.length, 1);
  assert.equal(badAe.messages[0].type, "AppendEntriesResp");
  assert.equal(badAe.messages[0].success, false);

  // 2. Delayed InstallSnapshotReq at lastIncludedIndex=2 <= commitIndex=3 (snapshotIndex=0):
  //    authorized via covered branch on Path 2A with matchIdx === max(0, 3) === 3!
  const genesis = { oldMembers: ["s1", "s2", "s3"], newMembers: ["s1", "s2", "s3"], inJoint: false };
  assert.equal(canSendInstallSnapshotResponse("ready", durable, 3, 2, genesis, 1, true, 3), true);
  const delayedSnap = s2.stepMessage({
    type: "InstallSnapshotReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s2",
    lastIncludedIndex: 2,
    lastIncludedTerm: 1,
    data: "{}",
    config: genesis,
  });
  assert.equal(delayedSnap.persist, undefined, "already-covered delayed snapshot takes Path 2A");
  assert.equal(delayedSnap.messages.length, 1);
  assert.equal(delayedSnap.messages[0].type, "InstallSnapshotResp");
  assert.equal(delayedSnap.messages[0].success, true);
  assert.equal(delayedSnap.messages[0].matchIdx, 3);
  assert.equal(s2.snapshotIndex, 0);
});

test("DurabilityGate Stage 3B: multi-entry batch [NoOp, A, B] advances lastApplied strictly +1 and gates client proposal completion", () => {
  const s1 = new RaftNode({ id: "s1", initialMembers: ["s1", "s2", "s3"] });
  driveReady(s1, s1.startElection());
  driveReady(
    s1,
    s1.stepMessage({
      type: "RequestVoteResp",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s2",
      to: "s1",
      granted: true,
    }),
  );
  // Log is now [NoOp@1]; propose A@2 and B@3
  const pA = s1.propose("A");
  assert.equal(pA.ok, true);
  assert.equal(pA.index, 2);
  assert.equal(pA.term, 1);
  s1.confirmPersist();
  const pB = s1.propose("B");
  assert.equal(pB.ok, true);
  assert.equal(pB.index, 3);
  assert.equal(pB.term, 1);
  s1.confirmPersist();

  // Single follower ack commits all three entries [NoOp@1, A@2, B@3] at once!
  const commitReady = s1.stepMessage({
    type: "AppendEntriesResp",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s2",
    to: "s1",
    success: true,
    matchIdx: 3,
    conflictTerm: 0,
    conflictIndex: 1,
  });
  assert.equal(commitReady.persist, undefined, "leader commit advancement without config change is Path 2A");
  assert.equal(s1.commitIndex, 3);
  assert.equal(s1.lastApplied, 0);

  // Out-of-order confirmApplied rejected!
  assert.equal(s1.confirmApplied(2), false);
  assert.equal(s1.confirmApplied(3), false);

  // Entry 1: NoOp -> never completes a client proposal
  const e1 = s1.nextEntryToApply();
  assert.deepEqual(e1, { index: 1, term: 1, payload: { tag: "noop" } });
  assert.equal(s1.canCompleteProposal(1, 1, "A"), false);
  assert.equal(s1.confirmApplied(1), true);
  assert.equal(s1.confirmApplied(1), false, "duplicate confirmApplied must fail");

  // Entry 2: Command("A") -> matches ONLY (2, 1, "A")
  const e2 = s1.nextEntryToApply();
  assert.deepEqual(e2, { index: 2, term: 1, payload: { tag: "command", command: "A" } });
  assert.equal(s1.canCompleteProposal(2, 2, "A"), false, "wrong term rejected");
  assert.equal(s1.canCompleteProposal(2, 1, "B"), false, "wrong command rejected");
  assert.equal(s1.canCompleteProposal(3, 1, "B"), false, "future index rejected");
  assert.equal(s1.canCompleteProposal(2, 1, "A"), true);
  assert.equal(s1.confirmApplied(2), true);

  // Entry 3: Command("B") -> matches ONLY (3, 1, "B")
  const e3 = s1.nextEntryToApply();
  assert.deepEqual(e3, { index: 3, term: 1, payload: { tag: "command", command: "B" } });
  assert.equal(s1.canCompleteProposal(3, 1, "B"), true);
  assert.equal(s1.confirmApplied(3), true);

  // Past commitIndex -> null & rejected
  assert.equal(s1.nextEntryToApply(), null);
  assert.equal(s1.confirmApplied(4), false);
});

test("DurabilityGate AppendEntries: rejected same-term divergent request leaves durable log unchanged (ordinary & snapshot-overlap)", () => {
  // Case 1: Ordinary reconciliation (snapshotIndex === 0)
  // Follower has [Command(1, "A")] at index 1; receives same-term [Command(1, "X"), Command(1, "B")]
  // starting at index 1 (prevLogIdx = 0). Must reject WITHOUT appending "B" or mutating durable log!
  const follower = new RaftNode({ id: "s2", initialMembers: ["s1", "s2", "s3"] });
  driveReady(
    follower,
    follower.stepMessage({
      type: "AppendEntriesReq",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s1",
      to: "s2",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [commandEntry(1, "A")],
      leaderCommit: 0,
    }),
  );
  assert.equal(follower.log.length, 1);

  const divOrdinary = follower.stepMessage({
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [commandEntry(1, "X"), commandEntry(1, "B")],
    leaderCommit: 2,
  });
  assert.equal(divOrdinary.persist, undefined, "rejected same-term divergent AppendEntries must not mutate durable state");
  assert.equal(follower.gatePhase, "ready");
  assert.equal(divOrdinary.messages.length, 1);
  assert.equal(divOrdinary.messages[0].type, "AppendEntriesResp");
  assert.equal(divOrdinary.messages[0].success, false);
  assert.deepEqual(follower.log, [commandEntry(1, "A")], "rejected request must leave log unchanged (no phantom B)");
  assert.equal(follower.commitIndex, 0);

  // Subsequent heartbeat with leaderCommit=2 can commit only index 1 ("A"), never the rejected "B"!
  const hb = follower.stepMessage({
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s2",
    prevLogIdx: 1,
    prevLogTerm: 1,
    entries: [],
    leaderCommit: 2,
  });
  assert.equal(hb.persist, undefined);
  assert.equal(follower.commitIndex, 1);
  assert.deepEqual(follower.log, [commandEntry(1, "A")]);

  // Higher-term request carrying same-term divergent entries [Command(1, "X"), Command(1, "B")]
  // persists ONLY the term step-down (currentTerm = 2), responds success:false, and leaves log unchanged!
  const divHigherTerm = follower.stepMessage({
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 2,
    from: "s3",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [commandEntry(1, "X"), commandEntry(1, "B")],
    leaderCommit: 2,
  });
  assert.ok(divHigherTerm.persist, "higher term still persists step-down");
  assert.deepEqual(divHigherTerm.persist.log, [commandEntry(1, "A")], "persisted WAL must NOT include rejected B");
  const { released: divHigherRel } = driveReady(follower, divHigherTerm);
  assert.equal(follower.currentTerm, 2);
  assert.deepEqual(follower.log, [commandEntry(1, "A")]);
  assert.equal(divHigherRel.messages.length, 1);
  assert.equal(divHigherRel.messages[0].type, "AppendEntriesResp");
  assert.equal(divHigherRel.messages[0].success, false);

  // Case 2: Snapshot-overlap reconciliation (prevLogIdx < snapshotIndex < prevLogIdx + entries.length)
  // Follower compacted index 1 ("S") with suffix [Command(1, "A")] at index 2.
  const snapFollower = new RaftNode({ id: "s2", initialMembers: ["s1", "s2", "s3"] });
  driveReady(
    snapFollower,
    snapFollower.stepMessage({
      type: "AppendEntriesReq",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s1",
      to: "s2",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [commandEntry(1, "S"), commandEntry(1, "A")],
      leaderCommit: 1,
    }),
  );
  const comp = snapFollower.compact(1, "snap-1", 1);
  assert.equal(comp.ok, true);
  driveReady(snapFollower, comp.ready);
  assert.equal(snapFollower.snapshotIndex, 1);
  assert.deepEqual(snapFollower.log, [commandEntry(1, "A")]);

  // Overlapping AppendEntries starting at prevLogIdx=0 with matching snapshot boundary term (1)
  // but divergent post-snapshot payload [Command(1, "X"), Command(1, "B")]!
  const divOverlap = snapFollower.stepMessage({
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s1",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [commandEntry(1, "S"), commandEntry(1, "X"), commandEntry(1, "B")],
    leaderCommit: 3,
  });
  assert.equal(divOverlap.persist, undefined, "rejected snapshot-overlap AppendEntries must not mutate durable state");
  assert.equal(snapFollower.gatePhase, "ready");
  assert.equal(divOverlap.messages.length, 1);
  assert.equal(divOverlap.messages[0].type, "AppendEntriesResp");
  assert.equal(divOverlap.messages[0].success, false);
  assert.equal(snapFollower.snapshotIndex, 1);
  assert.deepEqual(snapFollower.log, [commandEntry(1, "A")], "rejected snapshot-overlap request must leave suffix unchanged");
  assert.equal(snapFollower.commitIndex, 1);
});

test("ISSUES.md P1: 20,001-entry election (computeJointCommitIndex) and full-log replication (findFirstConflict) complete without stack overflow", () => {
  const N = 20_001;
  const members = ["s1", "s2", "s3"];
  const sharedLog = Array.from({ length: N }, (_, i) => commandEntry(1, `k${i + 1}`));
  const baseWal = {
    formatVersion: WAL_FORMAT_VERSION,
    currentTerm: 1,
    votedFor: "s1",
    snapshotIndex: 0,
    snapshotTerm: 0,
    snapshotData: "",
    snapshotConfig: { oldMembers: members, newMembers: members, inJoint: false },
    log: sharedLog,
  };

  // Direct verified-core O(log n) checks on 20,001 entries
  assert.equal(findFirstConflict(sharedLog, 0, sharedLog), N);
  assert.equal(computeCommitIndex(sharedLog, [N, N, 0], 3, 2, 0), 0);
  assert.equal(computeCommitIndex(sharedLog, [N, N, 0], 3, 1, 0), N);

  // 1. Election reproduction: restart s1 & s2 with 20,001 uncompacted term-1 entries and snapshotIndex=0.
  // s1 starts term-2 election, wins s2's vote, appends term-2 no-op at 20,002, runs computeJointCommitIndex,
  // and cleanly returns `persist` without RangeError (persist-before-send preserved!).
  const s1 = new RaftNode({ id: "s1", initialMembers: members, persisted: baseWal, preVote: false });
  const s2 = new RaftNode({ id: "s2", initialMembers: members, persisted: baseWal, preVote: false });
  assert.equal(s1.log.length, N);
  assert.equal(s1.commitIndex, 0);

  const electReady = s1.startElection();
  assert.ok(electReady.persist, "term-2 election must require persistence");
  const { released: electRel } = driveReady(s1, electReady);
  const rvToS2 = electRel.messages.find(m => m.type === "RequestVoteReq" && m.to === "s2");
  assert.ok(rvToS2);

  const voteReady = s2.stepMessage(rvToS2);
  assert.ok(voteReady.persist);
  const { released: voteRel } = driveReady(s2, voteReady);
  const rvResp = voteRel.messages.find(m => m.type === "RequestVoteResp" && m.to === "s1");
  assert.ok(rvResp && rvResp.type === "RequestVoteResp" && rvResp.granted);

  // Winning s2's vote appends term-2 no-op at 20,002 and invokes computeJointCommitIndex over 20,002 entries.
  const winReady = s1.stepMessage(rvResp);
  assert.ok(winReady.persist, "winning election with §8 no-op must return persist before sending RPCs");
  assert.equal(winReady.messages.length, 0, "zero RPCs emitted before persist confirmation");
  assert.equal(winReady.persist.log.length, N + 1);
  assert.equal(s1.log.length, N, "confirmed durable remains at 20,001 until confirmPersist()");
  const { released: winRel } = driveReady(s1, winReady);
  assert.equal(s1.role, "leader");
  assert.equal(s1.log.length, N + 1);

  // Replicate index 20,002 to s2 and verify leader commits 20,002 cleanly
  const aeToS2 = winRel.messages.find(m => m.type === "AppendEntriesReq" && m.to === "s2");
  assert.ok(aeToS2);
  const { released: s2Ack } = driveReady(s2, s2.stepMessage(aeToS2));
  const aeResp = s2Ack.messages.find(m => m.type === "AppendEntriesResp" && m.to === "s1");
  assert.ok(aeResp && aeResp.type === "AppendEntriesResp" && aeResp.success && aeResp.matchIdx === N + 1);
  driveReady(s1, s1.stepMessage(aeResp));
  assert.equal(s1.commitIndex, N + 1);

  // 2. Replication reproduction: send follower s2 an AppendEntriesReq with prevLogIdx=0 and all 20,001 matching entries
  const fullOverlapReady = s2.stepMessage({
    protocolVersion: RPC_PROTOCOL_VERSION,
    type: "AppendEntriesReq",
    term: 2,
    from: "s1",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: sharedLog,
    leaderCommit: 0,
  });
  assert.equal(fullOverlapReady.persist, undefined, "matching prefix must not truncate or mutate durable log");
  assert.equal(fullOverlapReady.messages.length, 1);
  assert.equal(fullOverlapReady.messages[0].type, "AppendEntriesResp");
  assert.equal(fullOverlapReady.messages[0].success, true);
  assert.equal(fullOverlapReady.messages[0].matchIdx, N);
  assert.equal(s2.log.length, N + 1, "longer matching suffix at 20,002 preserved");
});

test("DurabilityGate Option A exception atomicity: fn(), secondary rollback error, immediate auth, toPersistedState(), and confirmPersist() deferred auth fail closed and recover cleanly", () => {
  type NodePriv = {
    authorizeOutboundMessages: (...args: unknown[]) => unknown;
    toPersistedState: (...args: unknown[]) => unknown;
    restoreSnapshot: (...args: unknown[]) => unknown;
  };

  function assertHaltedWithZeroEffects(node: RaftNode) {
    assert.equal(node.gatePhase, "halted");
    assert.equal(node.canReadLocalState(), false, "guarded local reads must be blocked while halted");
    // No pending confirmation capable of releasing effects
    const c = node.confirmPersist();
    assert.equal(c.persist, undefined);
    assert.equal(c.messages.length, 0);
    assert.equal(c.installedSnapshot, undefined);
    // Subsequent transitions emit zero RPCs and zero persistence requests
    const t = node.tick();
    assert.equal(t.persist, undefined);
    assert.equal(t.messages.length, 0);
    const e = node.startElection();
    assert.equal(e.persist, undefined);
    assert.equal(e.messages.length, 0);
    const p = node.propose("after-halt");
    assert.equal(p.ok, false);
    assert.equal(p.ready.messages.length, 0);
    const r = node.stepMessage({
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "RequestVoteReq",
      term: node.currentTerm + 5,
      from: "s2",
      to: node.id,
      lastLogIdx: 0,
      lastLogTerm: 0,
    });
    assert.equal(r.persist, undefined);
    assert.equal(r.messages.length, 0);
  }

  // Sanity: ordinary rejection paths & awaiting_persist no-op behavior remain intact
  {
    const n = new RaftNode({ id: "s1", initialMembers: ["s1", "s2", "s3"], preVote: false });
    const awaiting = n.startElection();
    assert.ok(awaiting.persist);
    assert.equal(n.gatePhase, "awaiting_persist");
    assert.equal(n.tick().messages.length, 0);
    assert.equal(n.propose("blocked").ok, false);
    assert.equal(n.gatePhase, "awaiting_persist", "no-ops while awaiting_persist must not halt");
    const rel = n.confirmPersist();
    assert.equal(n.gatePhase, "ready");
    assert.ok(rel.messages.length > 0);
  }

  // Case 1: Exception inside fn() (throwing rng during startElection) -> rolls back preSnap, halts, recovers cleanly
  {
    let shouldThrow = false;
    const n = new RaftNode({
      id: "s1",
      initialMembers: ["s1", "s2", "s3"],
      preVote: false,
      rng: () => {
        if (shouldThrow) throw new Error("injected fn() fault");
        return 0.5;
      },
    });
    const saved = n.persistedSnapshot();
    shouldThrow = true;
    assert.throws(() => n.startElection(), /injected fn\(\) fault/);
    assert.equal(n.currentTerm, 0, "preSnap term must be restored");
    assert.equal(n.votedFor, "", "preSnap votedFor must be restored");
    assert.equal(n.role, "follower", "preSnap role must be restored");
    assertHaltedWithZeroEffects(n);

    // Recovery from storage works cleanly
    const recovered = new RaftNode({ id: "s1", initialMembers: ["s1", "s2", "s3"], persisted: saved, preVote: false });
    assert.equal(recovered.gatePhase, "ready");
    assert.equal(recovered.canReadLocalState(), true);
    assert.ok(recovered.startElection().persist);
  }

  // Case 1b: Halt survives even if restoreSnapshot() itself throws during rollback, and original error is rethrown!
  {
    let shouldThrow = false;
    const n = new RaftNode({
      id: "s1",
      initialMembers: ["s1", "s2", "s3"],
      preVote: false,
      rng: () => {
        if (shouldThrow) throw new Error("primary stage1 error");
        return 0.5;
      },
    });
    (n as unknown as NodePriv).restoreSnapshot = () => {
      throw new Error("secondary restore error");
    };
    shouldThrow = true;
    assert.throws(() => n.startElection(), /primary stage1 error/);
    assertHaltedWithZeroEffects(n);
  }

  // Case 2: Exception inside immediate Path 2A authorization -> rolls back commitIndex advancement, halts, recovers
  {
    const follower = new RaftNode({ id: "s2", initialMembers: ["s1", "s2", "s3"], preVote: false });
    const initReady = follower.stepMessage({
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "AppendEntriesReq",
      term: 1,
      from: "s1",
      to: "s2",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [commandEntry(1, "A")],
      leaderCommit: 0,
    });
    const saved = initReady.persist!;
    follower.confirmPersist();
    assert.equal(follower.commitIndex, 0);

    (follower as unknown as NodePriv).authorizeOutboundMessages = () => {
      throw new Error("injected immediate auth fault");
    };
    assert.throws(
      () =>
        follower.stepMessage({
          protocolVersion: RPC_PROTOCOL_VERSION,
          type: "AppendEntriesReq",
          term: 1,
          from: "s1",
          to: "s2",
          prevLogIdx: 1,
          prevLogTerm: 1,
          entries: [],
          leaderCommit: 1,
        }),
      /injected immediate auth fault/,
    );
    assert.equal(follower.commitIndex, 0, "Path 2A rollback must restore preSnap commitIndex");
    assertHaltedWithZeroEffects(follower);

    const recovered = new RaftNode({ id: "s2", initialMembers: ["s1", "s2", "s3"], persisted: saved, preVote: false });
    assert.equal(recovered.gatePhase, "ready");
    assert.equal(recovered.canReadLocalState(), true);
    assert.equal(recovered.log.length, 1);
  }

  // Case 3: Exception inside toPersistedState() (Path 2B) -> rolls back, halts, and leaves NO pending confirmation!
  {
    const n = new RaftNode({ id: "s1", initialMembers: ["s1", "s2", "s3"], preVote: false });
    const saved = n.persistedSnapshot();
    (n as unknown as NodePriv).toPersistedState = () => {
      throw new Error("injected toPersistedState fault");
    };
    assert.throws(() => n.startElection(), /injected toPersistedState fault/);
    assert.equal(n.currentTerm, 0, "durable term must stay at preSnap");
    assert.equal(n.role, "follower");
    // Specifically verifies the bug reproduced on b882d82: confirmPersist() MUST NOT release anything!
    assertHaltedWithZeroEffects(n);
    assert.equal(n.currentTerm, 0, "confirmPersist() after toPersistedState throw must not advance durable state");

    const recovered = new RaftNode({ id: "s1", initialMembers: ["s1", "s2", "s3"], persisted: saved, preVote: false });
    assert.equal(recovered.gatePhase, "ready");
    assert.equal(recovered.canReadLocalState(), true);
  }

  // Case 4: Exception inside deferred authorization during confirmPersist() AFTER successful storage.save() ->
  // MUST retain the newly confirmed durable state (matching storage!), latch halted, emit zero effects, and recover!
  {
    const n = new RaftNode({ id: "s1", initialMembers: ["s1", "s2", "s3"], preVote: false });
    const electReady = n.startElection();
    assert.ok(electReady.persist);
    // Simulate successful storage.save(electReady.persist)
    const persistedOnDisk = electReady.persist;
    assert.equal(persistedOnDisk.currentTerm, 1);
    assert.equal(persistedOnDisk.votedFor, "s1");

    (n as unknown as NodePriv).authorizeOutboundMessages = () => {
      throw new Error("injected deferred auth fault");
    };
    assert.throws(() => n.confirmPersist(), /injected deferred auth fault/);

    // Must retain the newly persisted durable state (term 1, votedFor s1) so memory agrees with disk!
    assert.equal(n.currentTerm, 1, "confirmPersist() failure must retain newly persisted currentTerm");
    assert.equal(n.votedFor, "s1", "confirmPersist() failure must retain newly persisted votedFor");
    assertHaltedWithZeroEffects(n);

    // Recovering from storage observes the newly persisted term 1 cleanly
    const recovered = new RaftNode({
      id: "s1",
      initialMembers: ["s1", "s2", "s3"],
      persisted: persistedOnDisk,
      preVote: false,
    });
    assert.equal(recovered.gatePhase, "ready");
    assert.equal(recovered.canReadLocalState(), true);
    assert.equal(recovered.currentTerm, 1);
    assert.equal(recovered.votedFor, "s1");
  }
});
