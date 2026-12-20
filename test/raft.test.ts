import { test } from "node:test";
import assert from "node:assert/strict";
import { RaftCluster } from "../src/cluster";
import {
  computeCommitIndex,
  countVotes,
  findFirstConflict,
  findQuorumOverlap,
  isQuorum,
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
    { term: 1, command: "A" },
    { term: 1, command: "B" },
    { term: 2, command: "C" },
  ];
  const stalePrefix: LogEntry[] = [{ term: 1, command: "A" }];
  assert.equal(findFirstConflict(followerLog, 0, stalePrefix), 1);
  const merged = mergeLog(followerLog, 0, stalePrefix);
  assert.deepEqual(merged, followerLog);
});

test("mergeLog truncates only from the first conflicting term on divergence", () => {
  const followerLog: LogEntry[] = [
    { term: 1, command: "A" },
    { term: 1, command: "B" },
    { term: 1, command: "OLD" },
  ];
  const incoming: LogEntry[] = [
    { term: 1, command: "B" },
    { term: 3, command: "NEW" },
  ];
  assert.equal(findFirstConflict(followerLog, 1, incoming), 1);
  const merged = mergeLog(followerLog, 1, incoming);
  assert.deepEqual(merged, [
    { term: 1, command: "A" },
    { term: 1, command: "B" },
    { term: 3, command: "NEW" },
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
  const log: LogEntry[] = Array.from({ length: 250 }, (_, i) => ({
    term: i < 100 ? 1 : 2,
    command: `cmd-${i + 1}`,
  }));
  // 4 of 7 nodes (quorum!) have reached 210, 3 of 7 have reached 250
  const matchIndices = [250, 250, 250, 210, 120, 80, 0];
  assert.equal(computeCommitIndex(log, matchIndices, nodeIds.length, 2, 0), 210);
  // In term 3, none of the entries are from term 3 -> must NOT advance commitIndex!
  assert.equal(computeCommitIndex(log, matchIndices, nodeIds.length, 3, 0), 0);
});
