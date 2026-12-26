/**
 * Zero-Reconstruction Integrated `quint-connect` MBT (`DESIGN_VERIFICATION.md` §5.3):
 *
 * Replays 150 traces (~9,000+ steps) from `specs/raft_integrated.qnt` directly
 * against 4 real `RaftNode` instances (`s1..s3` original voters + `s4` non-voting
 * joiner) + fault-injectable storage + non-idempotent `HistoryStateMachine`s
 * (both with and without `reset()`).
 *
 * Checks exact state agreement on every step across:
 *   - `durable` vs `disk` (including pre-rename and post-rename `persistFail`),
 *   - `gatePhase`, `applyStatus`, `commitIndex`, `lastApplied`, `config`,
 *   - `nextIndex`/`matchIndex`, `appliedHistory`, `ackedClientWrites`, and
 *   - all 6 RPC bags (`rvReqs`, `rvResps`, `aeReqs`, `aeResps`, `snapReqs`, `snapResps`)
 *     with ZERO synthetic RPC reconstruction!
 */

import assert from "node:assert/strict";
import { createIntegratedDriver, runIntegratedMBT } from "./mbt-integrated-harness";

// Deterministic 23-step overwritten-proposal replay (mirrors `overwrittenProposalNotAckedTest`):
// proves `applyNext` in the MBT driver checks pending-proposal identity against the applied entry
// and never acknowledges a proposal overwritten in a higher term.
{
  const drv = createIntegratedDriver();
  drv.step("timeout", { id: "s1" });
  drv.step("persistOk", { id: "s1" });
  drv.step("deliverRVReq", { req: { term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 } });
  drv.step("persistOk", { id: "s2" });
  drv.step("deliverRVResp", { resp: { term: 1, from: "s2", to: "s1", granted: true } });
  drv.step("persistOk", { id: "s1" });
  drv.step("proposeCmd", { leader: "s1", cmd: "A" });
  drv.step("persistOk", { id: "s1" });
  drv.step("timeout", { id: "s2" });
  drv.step("persistOk", { id: "s2" });
  drv.step("deliverRVReq", { req: { term: 2, from: "s2", to: "s3", lastLogIdx: 0, lastLogTerm: 0 } });
  drv.step("persistOk", { id: "s3" });
  drv.step("deliverRVResp", { resp: { term: 2, from: "s3", to: "s2", granted: true } });
  drv.step("persistOk", { id: "s2" });
  drv.step("proposeCmd", { leader: "s2", cmd: "B" });
  drv.step("persistOk", { id: "s2" });
  drv.step("deliverAEReq", {
    req: {
      term: 2,
      from: "s2",
      to: "s3",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [
        { term: 2, payload: { tag: "Noop", value: [] } },
        { term: 2, payload: { tag: "Command", value: { command: "B" } } },
      ],
      leaderCommit: 0,
    },
  });
  drv.step("persistOk", { id: "s3" });
  drv.step("deliverAEResp", {
    resp: { term: 2, from: "s3", to: "s2", success: true, matchIdx: 2, conflictTerm: 0, conflictIndex: 1 },
  });
  drv.step("deliverAEReq", {
    req: {
      term: 2,
      from: "s2",
      to: "s1",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [
        { term: 2, payload: { tag: "Noop", value: [] } },
        { term: 2, payload: { tag: "Command", value: { command: "B" } } },
      ],
      leaderCommit: 2,
    },
  });
  drv.step("persistOk", { id: "s1" });
  drv.step("applyNext", { id: "s1" });
  drv.step("applyNext", { id: "s1" });
  const st = drv.getState();
  assert.equal(st.ackedClientWrites.size, 0, "overwritten pending proposal must not be acknowledged");
}

const stats = await runIntegratedMBT({
  nTraces: 150,
  maxSteps: 80,
  seed: "0x42",
  checkRequiredActions: true,
});

console.log(
  `ok   Integrated RaftNode MBT: replayed ${stats.tracesReplayed} traces (${stats.totalSteps} verified steps) against 4 real RaftNode + FaultDisk + HistoryStateMachine instances (zero reconstructed RPCs, all 6 RPC bags + durable/disk + ackedClientWrites)`,
);
console.log("     action coverage:", JSON.stringify(stats.actionCounts));
console.log(
  "     gate/rpc/recovery stats:",
  JSON.stringify({
    rpcEmitted: stats.rpcEmitted,
    persistedReleases: stats.persistedReleases,
    immediateReleases: stats.immediateReleases,
    persistFailsOld: stats.persistFailsOld,
    persistFailsNew: stats.persistFailsNew,
    crashesBeforeConfirm: stats.crashesBeforeConfirm,
    failApplies: stats.failApplies,
    snapshotRestores: stats.snapshotRestores,
    appliedEntries: stats.appliedEntries,
    ackedWrites: stats.ackedWrites,
  }),
);

assert.ok(stats.tracesReplayed >= 100, "expected >= 100 integrated MBT traces");
assert.ok(stats.rpcEmitted.rvReqs > 0 && stats.rpcEmitted.rvResps > 0);
assert.ok(stats.rpcEmitted.aeReqs > 0 && stats.rpcEmitted.aeResps > 0);
assert.ok(stats.rpcEmitted.snapReqs > 0 && stats.rpcEmitted.snapResps > 0);
assert.ok(stats.persistedReleases > 0 && stats.immediateReleases > 0);
assert.ok(stats.persistFailsOld > 0 && stats.persistFailsNew > 0);
assert.ok(stats.crashesBeforeConfirm > 0 && stats.failApplies > 0);
assert.ok(stats.snapshotRestores > 0 && stats.appliedEntries > 0 && stats.ackedWrites > 0);
