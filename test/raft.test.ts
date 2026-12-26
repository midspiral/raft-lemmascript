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
import { RaftNode, type RaftMessage } from "../src/node";
import { WAL_FORMAT_VERSION, type PersistedState } from "../src/storage";
import {
  canAcceptSnapshot,
  canCompactLog,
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
  });
  assert.equal(follower.commitIndex, 1);

  // New leader sends a partial RPC covering only index 1 with leaderCommit=2
  const r1 = follower.stepMessage({
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 2,
    from: "s3",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [commandEntry(1, "A")],
    leaderCommit: 2,
  });
  assert.equal(follower.commitIndex, 1, "must not commit unverified entry #2");
  assert.equal(r1.committedEntries.length, 0);

  // Compacted (snapshotIndex > 0) case: stale RPC wholly behind snapshotIndex must not commit unverified suffix
  assert.equal(follower.compact(1, "snap-1", 1).ok, true);
  assert.equal(follower.snapshotIndex, 1);
  assert.equal(follower.log.length, 1); // still holds uncommitted entry #2
  const r2 = follower.stepMessage({
    type: "AppendEntriesReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 2,
    from: "s3",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [commandEntry(1, "A")],
    leaderCommit: 2,
  });
  assert.equal(follower.commitIndex, 1, "stale pre-snapshot RPC must not commit unverified suffix entry #2");
  assert.equal(r2.committedEntries.length, 0);
});

test("RaftNode: stale rejected AppendEntriesResp does not regress nextIndex, and equal-matchIdx success repairs nextIndex with snapshots", () => {
  const leader = new RaftNode({ id: "s1", peers: ["s2", "s3"] });
  leader.startElection();
  const won = leader.stepMessage({
    type: "RequestVoteResp",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s2",
    to: "s1",
    granted: true,
  });
  assert.equal(leader.role, "leader");
  // Raft §8: election appends & persists a current-term no-op at index 1 and ships it immediately
  assert.ok(won.persist, "leader election no-op must be persisted before send");
  assert.equal(leader.lastLogIndex(), 1);
  assert.equal(leader.log[0].payload.tag, "noop");
  assert.ok(
    won.messages.every(
      m => m.type === "AppendEntriesReq" && m.prevLogIdx === 0 && m.entries.length === 1 && m.entries[0].payload.tag === "noop",
    ),
  );

  leader.propose("c1"); // index 2
  leader.propose("c2"); // index 3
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
  });
  assert.equal(leader.matchIndex.get("s2"), 3);
  assert.equal(leader.nextIndex.get("s2"), 4);
  assert.equal(leader.commitIndex, 3);

  // Compact leader through index 3 and append entry #4
  assert.equal(leader.compact(3, "snap-3", 3).ok, true);
  leader.propose("c3"); // index 4

  // Delayed/stale rejection from earlier in term 1 must not rewind nextIndex or trigger infinite retries
  const staleReject = leader.stepMessage({
    type: "AppendEntriesResp",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s2",
    to: "s1",
    success: false,
    matchIdx: 0,
    conflictTerm: 1,
    conflictIndex: 1,
  });
  assert.equal(leader.nextIndex.get("s2"), 4);
  assert.equal(staleReject.messages.length, 0);

  // Even if nextIndex somehow lagged behind matchIndex + 1, a subsequent equal-matchIdx
  // AppendEntriesResp or InstallSnapshotResp repairs nextIndex to matchIndex + 1!
  leader.nextIndex.set("s2", 2);
  const repairedAe = leader.stepMessage({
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
  assert.equal(leader.nextIndex.get("s2"), 4);
  assert.equal(repairedAe.messages.length, 1);
  assert.equal(repairedAe.messages[0].type, "AppendEntriesReq");
  assert.equal(repairedAe.messages[0].prevLogIdx, 3);

  leader.nextIndex.set("s2", 2);
  const repairedSnap = leader.stepMessage({
    type: "InstallSnapshotResp",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s2",
    to: "s1",
    success: true,
    matchIdx: 3,
  });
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
  const rvReady = s4.stepMessage({
    type: "RequestVoteReq",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 2,
    from: "s2",
    to: "s4",
    lastLogIdx: 1,
    lastLogTerm: 1,
  });
  assert.ok(rvReady.persist);
  assert.equal(rvReady.messages.length, 1);
  assert.equal(rvReady.messages[0].type, "RequestVoteResp");
  assert.equal(rvReady.messages[0].granted, true);
  assert.equal(s4.votedFor, "s2");
});

test("RaftNode §6: removed leader broadcasts committed C_new before stepping down, and 1-node shrink commits cleanly", () => {
  // Case A: s1 leads {s1, s2, s3} -> {s2, s3, s4}; when C_new commits, s1 broadcasts leaderCommit before stepping down
  const s1 = new RaftNode({ id: "s1", peers: ["s2", "s3"] });
  s1.startElection();
  s1.stepMessage({ type: "RequestVoteResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", granted: true });
  assert.equal(s1.role, "leader");
  // Index 1 is election no-op; commit index 1 first
  s1.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", success: true, matchIdx: 1, conflictTerm: 0, conflictIndex: 1 });
  assert.equal(s1.commitIndex, 1);

  assert.equal(s1.proposeConfigChange(["s2", "s3", "s4"]).ok, true);
  // C_old,new at index 2 needs majority of {s1,s2,s3} (s1+s2) AND majority of {s2,s3,s4} (s2+s4)
  s1.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", success: true, matchIdx: 2, conflictTerm: 0, conflictIndex: 1 });
  s1.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s4", to: "s1", success: true, matchIdx: 2, conflictTerm: 0, conflictIndex: 1 });
  // C_old,new committed -> C_new appended at index 3!
  assert.equal(s1.config.inJoint, false);
  assert.deepEqual(s1.config.oldMembers, ["s2", "s3", "s4"]);
  assert.equal(s1.lastLogIndex(), 3);

  // Replicate C_new (index 3) to majority of C_new ({s2, s4})
  s1.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", success: true, matchIdx: 3, conflictTerm: 0, conflictIndex: 1 });
  const finalReady = s1.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s4", to: "s1", success: true, matchIdx: 3, conflictTerm: 0, conflictIndex: 1 });
  assert.equal(s1.role, "follower");
  assert.equal(s1.commitIndex, 3);
  const aeNotifs = finalReady.messages.filter(m => m.type === "AppendEntriesReq");
  assert.equal(aeNotifs.length, 3);
  assert.ok(aeNotifs.every(m => m.type === "AppendEntriesReq" && m.leaderCommit === 3));

  // Case B: shrinking {s1, s2, s3} -> {s1} commits C_new immediately once C_old,new commits
  const solo = new RaftNode({ id: "s1", peers: ["s2", "s3"] });
  solo.startElection();
  solo.stepMessage({ type: "RequestVoteResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", granted: true });
  solo.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", success: true, matchIdx: 1, conflictTerm: 0, conflictIndex: 1 });
  assert.equal(solo.proposeConfigChange(["s1"]).ok, true);
  solo.stepMessage({ type: "AppendEntriesResp", protocolVersion: RPC_PROTOCOL_VERSION, term: 1, from: "s2", to: "s1", success: true, matchIdx: 2, conflictTerm: 0, conflictIndex: 1 });
  assert.equal(solo.config.inJoint, false);
  assert.deepEqual(solo.config.oldMembers, ["s1"]);
  assert.equal(solo.commitIndex, 3);
  assert.equal(solo.role, "leader");
});

test("RaftNode §7+§6 (NC-5a): joining node cannot compact into empty-membership snapshot, and duplicate/empty configs are rejected", () => {
  const s4 = new RaftNode({ id: "s4", initialMembers: [] });
  const jointCfg = { oldMembers: ["s1", "s2", "s3"], newMembers: ["s2", "s3", "s4"], inJoint: true };
  const newCfg = { oldMembers: ["s2", "s3", "s4"], newMembers: ["s2", "s3", "s4"], inJoint: false };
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
  });
  assert.equal(s4.commitIndex, 4);

  // Verified helper directly rejects empty-config prefix compaction and duplicate members!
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

  // Compacting before index 3 would leave snapshotConfig.oldMembers === [] -> must be refused!
  assert.equal(s4.compact(2, "snap-2", 2).ok, false);
  assert.equal(s4.snapshotIndex, 0);

  // Compacting at index 3 with matching snapshotAppliedIndex=3 captures a non-empty config -> succeeds!
  assert.equal(s4.compact(3, "snap-3", 3).ok, true);
  assert.equal(s4.snapshotIndex, 3);
  assert.deepEqual(s4.snapshotConfig.oldMembers, ["s1", "s2", "s3"]);
  assert.equal(s4.snapshotConfig.inJoint, true);

  // Existing voter rejects empty-membership and duplicate-member InstallSnapshotReq fail-closed
  // BEFORE mutating term, vote, role, leaderId, or persisting anything (even with a higher term!)
  const leader = new RaftNode({ id: "s1", initialMembers: ["s1", "s2", "s3"] });
  leader.startElection();
  leader.stepMessage({
    type: "RequestVoteResp",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 1,
    from: "s2",
    to: "s1",
    granted: true,
  });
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

  // Duplicate/empty/sparse member arrays rejected across bootstrap, proposeConfigChange, and snapshots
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
  solo.startElection();
  assert.equal(solo.proposeConfigChange(["s1", "s1"]).ok, false);
  assert.equal(solo.proposeConfigChange(["s1", ""]).ok, false);
  assert.equal(solo.proposeConfigChange(sparseMembers).ok, false);
});

test("RaftNode §7 (NC-5b): compaction requires explicit capture index and rejects snapshot-to-index mismatch", () => {
  const s1 = new RaftNode({ id: "s1", initialMembers: ["s1"], appendNoOpOnElection: false });
  const kv = new KVStateMachine();
  s1.startElection();
  assert.equal(s1.role, "leader");

  // Commit write #1 (index 1) and write #2 (index 2), capture KV snapshot at index 2
  const r1 = s1.propose(JSON.stringify({ op: "set", key: "k1", value: "v1" }));
  const r2 = s1.propose(JSON.stringify({ op: "set", key: "k2", value: "v2" }));
  for (const e of [...r1.ready.committedEntries, ...r2.ready.committedEntries]) {
    if (e.payload.tag === "command") kv.apply(e.payload.command, e.index);
  }
  const snapAt2 = kv.snapshot();
  const snapAt2Index = kv.lastAppliedIndex;
  assert.equal(snapAt2Index, 2);

  // Commit write #3 (index 3) AFTER capturing snapAt2 -> lastApplied is now 3!
  const r3 = s1.propose(JSON.stringify({ op: "set", key: "k3", value: "v3" }));
  for (const e of r3.ready.committedEntries) {
    if (e.payload.tag === "command") kv.apply(e.payload.command, e.index);
  }
  assert.equal(s1.commitIndex, 3);
  assert.equal(s1.lastApplied, 3);

  // Verified contract directly rejects compactTo != snapshotAppliedIndex and compactTo > lastApplied
  assert.equal(canCompactLog(0, 3, 3, 2, s1.snapshotConfig, s1.log, 3), false);
  assert.equal(canCompactLog(0, 3, 2, 3, s1.snapshotConfig, s1.log, 3), false);
  assert.equal(canCompactLog(0, 3, 3, 3, s1.snapshotConfig, s1.log, 2), false);
  assert.equal(canCompactLog(0, 3, 3, 2, s1.snapshotConfig, s1.log, 2), true);

  // Omitting snapshotAppliedIndex (legacy 2-arg call) MUST fail closed instead of defaulting to lastApplied!
  const omittedCaptureIdx = (s1.compact as unknown as (to: number, data: string) => { ok: boolean })(3, snapAt2);
  assert.equal(omittedCaptureIdx.ok, false, "omitting explicit snapshotAppliedIndex must fail closed");
  assert.equal(s1.snapshotIndex, 0);

  // Compacting through index 3 with stale snapAt2 (captured at index 2) MUST fail (would lose k3!)
  const staleAt3 = s1.compact(3, snapAt2, snapAt2Index);
  assert.equal(staleAt3.ok, false);
  assert.equal(s1.snapshotIndex, 0);

  // Compacting through index 2 with snapAt3 (captured at index 3) MUST fail (would replay index 3!)
  const snapAt3 = kv.snapshot();
  const aheadAt2 = s1.compact(2, snapAt3, 3);
  assert.equal(aheadAt2.ok, false);
  assert.equal(s1.snapshotIndex, 0);

  // Matching boundary compact(2, snapAt2, 2) retains index 3 in suffix so restart preserves k1, k2, AND k3!
  assert.equal(s1.compact(2, snapAt2, snapAt2Index).ok, true);
  assert.equal(s1.snapshotIndex, 2);
  assert.equal(s1.log.length, 1);
  const restarted = new RaftNode({ id: "s1", initialMembers: ["s1"], persisted: s1.persistedSnapshot() });
  const kvRestart = new KVStateMachine();
  kvRestart.restore(restarted.snapshotData);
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

  // Recovery with 20,001 entries must not stack overflow and must find the config at index 10,000
  const decoded = decodePersistedState(wal);
  const node = new RaftNode({ id: "s1", initialMembers: ["s1"], persisted: decoded });
  assert.equal(node.lastLogIndex(), 20001);
  assert.deepEqual(node.config.oldMembers, ["s1", "s2", "s3"]);
  assert.equal(node.lastConfigIndex, 10000);

  // Advance commit/applied through all 20,001 entries and exercise BOTH small-prefix (retaining 20,000)
  // and full-prefix (scanning 20,000) live compactions without stack overflow!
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
  });
  assert.equal(node.commitIndex, 20001);
  assert.equal(node.lastApplied, 20001);

  const partial = node.compact(1, "snap-1", 1);
  assert.equal(partial.ok, true);
  assert.equal(node.snapshotIndex, 1);
  assert.equal(node.log.length, 20000);

  const full = node.compact(20001, "snap-20001", 20001);
  assert.equal(full.ok, true);
  assert.equal(node.snapshotIndex, 20001);
  assert.equal(node.log.length, 0);
  assert.deepEqual(node.snapshotConfig.oldMembers, ["s1", "s2", "s3"]);
});

test("RaftNode & verified core: valid non-joint config with empty newMembers satisfies preconditions across WAL recovery, election, and commit", () => {
  const nonJointEmptyNew = { oldMembers: ["s1", "s2", "s3"], newMembers: [] as string[], inJoint: false };
  assert.equal(isValidVotingConfig(nonJointEmptyNew), true);
  // Preconditions on verified helpers accept newSize = 0 when inJoint === false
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
  s1.startElection();
  s1.stepMessage({
    type: "RequestVoteResp",
    protocolVersion: RPC_PROTOCOL_VERSION,
    term: 2,
    from: "s2",
    to: "s1",
    granted: true,
  });
  assert.equal(s1.role, "leader");
  const prop = s1.propose("after-nonjoint-recovery");
  assert.equal(prop.ok, true);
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
  });
  assert.equal(s1.commitIndex, prop.index);
});

test("RaftNode §5+§6: application commands matching legacy internal prefixes never collide with internal entries", () => {
  const s1 = new RaftNode({ id: "s1", initialMembers: ["s1"] });
  s1.startElection();
  assert.equal(s1.role, "leader");

  const spoofNoop = s1.propose("__raft_noop__");
  assert.equal(spoofNoop.ok, true);
  assert.equal(spoofNoop.ready.committedEntries.length, 1);
  assert.deepEqual(spoofNoop.ready.committedEntries[0].payload, { tag: "command", command: "__raft_noop__" });

  const spoofCfg = s1.propose('__raft_cfg__:{"oldMembers":["evil"],"newMembers":["evil"],"inJoint":false}');
  assert.equal(spoofCfg.ok, true);
  assert.equal(spoofCfg.ready.committedEntries.length, 1);
  assert.deepEqual(spoofCfg.ready.committedEntries[0].payload, {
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
  s1.startElection();
  s1.propose("__raft_noop__");
  s1.propose('__raft_cfg__:{"oldMembers":["evil"],"newMembers":["evil"],"inJoint":false}');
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
        const ready = nodes.get(msg.to)!.stepMessage(msg);
        if (msg.type === "RequestVoteReq" && ready.messages[0]?.type === "RequestVoteResp" && !ready.messages[0].granted) {
          rejected += 1;
        }
        queue.push(...ready.messages);
      }
      return rejected;
    };

    const initQ = [...nodes.get("A")!.startElection().messages];
    deliverAll(initQ);
    assert.equal(nodes.get("A")!.role, "leader");
    assert.equal(nodes.get("A")!.currentTerm, 1);

    // Run under partition filter
    let rejectedVotes = 0;
    for (let tick = 0; tick < maxTicks; tick++) {
      const q: RaftMessage[] = [];
      for (const n of nodes.values()) {
        q.push(...n.tick().messages);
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
  const q: RaftMessage[] = [...prop.ready.messages];
  while (q.length > 0) {
    const m = q.shift()!;
    if (!symEdges.has(`${m.from}:${m.to}`)) continue;
    q.push(...sym.nodes.get(m.to)!.stepMessage(m).messages);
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
      q.push(...n.tick().messages);
    }
    while (q.length > 0) {
      const m = q.shift()!;
      // Drop ALL incoming traffic to A; A->B, A->C, and B<->C remain healthy.
      if (m.to === "A") continue;
      const ready = nodes.get(m.to)!.stepMessage(m);
      if (
        m.type === "RequestVoteReq" &&
        m.from === "A" &&
        ready.messages[0]?.type === "RequestVoteResp" &&
        ready.messages[0].granted
      ) {
        realVoteGrantsToA += 1;
      }
      q.push(...ready.messages);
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
