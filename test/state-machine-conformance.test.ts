/**
 * Milestone 2 — Independent State-Machine Reference Model & Recovery Conformance Suite.
 *
 * Discharges empirically the concrete state-machine & codec hypotheses assumed by
 * `proofs/raft_recovery.dfy` (Theorems 4-6):
 *   1. Codec Round-Trip Law: Decode(Encode(s)) == s on reachable states (including
 *      adversarial prototype-named keys like "__proto__", "constructor", "toString").
 *   2. Index Fidelity Law: apply(cmd, index) preserves 1-based Raft indices so
 *      [Command("A")] and [NoOp, Command("A")] remain observationally distinct.
 *   3. Clean Initialization / Reset Law: fresh init never calls restore(""), and
 *      in-place restart at snapshotIndex === 0 (via reset() or initial-snapshot restore)
 *      produces zero duplicate effects on non-idempotent state machines.
 *   4. Recovery Equivalence Law: for every compaction boundary s in [0..n], restoring
 *      the snapshot captured at s and replaying entries[s..n] matches replaying
 *      entries[0..n] from scratch AND matches an independent reference oracle.
 *   5. Mandatory Negative Controls (NC-2, NC-2b, NC-2c, NC-5): deliberately injected
 *      snapshot key loss, index erasure, broken reset, and snapshot-to-index mismatch
 *      MUST fail the conformance checks / verified guards.
 */

import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { commandEntry, configEntry, noopEntry, RPC_PROTOCOL_VERSION } from "../src/codec";
import { KVStateMachine, type KVCommand, type StateMachine } from "../src/kv";
import { RaftNode } from "../src/node";
import { canCompactLog, type IndexedCommand, type LogEntry } from "../src/raft";
import { FileStorage } from "../src/storage";

// ── Independent KV Reference Oracle (zero Map, zero Object, zero JSON state) ─

export interface KVObservable {
  lastAppliedIndex: number;
  pairs: [string, string][];
}

/**
 * Reference model for `KVStateMachine` backed solely by a linear association list
 * with strict `===` string equality. Shares NO data structures or JSON snapshot
 * serialization logic with `KVStateMachine`.
 */
export class KVRefModel {
  private bindings: [string, string][] = [];
  lastAppliedIndex = 0;

  private findIdx(key: string): number {
    for (let i = 0; i < this.bindings.length; i++) {
      if (this.bindings[i][0] === key) return i;
    }
    return -1;
  }

  get(key: string): string | undefined {
    const idx = this.findIdx(key);
    return idx >= 0 ? this.bindings[idx][1] : undefined;
  }

  applyOp(op: KVCommand, index: number): unknown {
    this.lastAppliedIndex = index;
    const idx = this.findIdx(op.key);
    switch (op.op) {
      case "set": {
        const prev = idx >= 0 ? this.bindings[idx][1] : null;
        if (idx >= 0) this.bindings[idx] = [op.key, op.value];
        else this.bindings.push([op.key, op.value]);
        return prev;
      }
      case "del": {
        if (idx < 0) return false;
        this.bindings.splice(idx, 1);
        return true;
      }
      case "cas": {
        const cur = idx >= 0 ? this.bindings[idx][1] : null;
        if (cur !== op.expected) return false;
        if (idx >= 0) this.bindings[idx] = [op.key, op.value];
        else this.bindings.push([op.key, op.value]);
        return true;
      }
    }
  }

  applyCommandString(raw: string, index: number): unknown {
    const parsed = JSON.parse(raw) as KVCommand;
    return this.applyOp(parsed, index);
  }

  observe(): KVObservable {
    const sorted = [...this.bindings].sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0));
    return { lastAppliedIndex: this.lastAppliedIndex, pairs: sorted };
  }

  static replayLog(entries: LogEntry[], upToIndex = entries.length): { model: KVRefModel; results: unknown[] } {
    const model = new KVRefModel();
    const results: unknown[] = [];
    for (let i = 0; i < upToIndex; i++) {
      const e = entries[i];
      if (e.payload.tag === "command") {
        results.push(model.applyCommandString(e.payload.command, i + 1));
      }
    }
    return { model, results };
  }
}

export function observeKV(kv: KVStateMachine, probeKeys: readonly string[]): KVObservable {
  const entriesObj = kv.entries();
  assert.equal(Object.getPrototypeOf(entriesObj), Object.prototype, "KV entries() prototype must stay clean");
  const ownKeys = Object.getOwnPropertyNames(entriesObj).sort();
  const pairs: [string, string][] = ownKeys.map(k => {
    const val = entriesObj[k];
    assert.equal(kv.get(k), val, `KV entries()[${JSON.stringify(k)}] must match kv.get()`);
    return [k, val];
  });
  for (const k of probeKeys) {
    const inEntries = Object.prototype.hasOwnProperty.call(entriesObj, k);
    const got = kv.get(k);
    if (got === undefined) {
      assert.equal(inEntries, false, `deleted/absent key ${JSON.stringify(k)} must not appear in entries()`);
    } else {
      assert.equal(inEntries, true, `present key ${JSON.stringify(k)} must appear as own property in entries()`);
      assert.equal(entriesObj[k], got);
    }
  }
  return { lastAppliedIndex: kv.lastAppliedIndex, pairs };
}

// ── Reusable StateMachine Contract Conformance Harness ───────────────────────

export interface StateMachineContractOptions<M extends StateMachine<R>, R, Obs> {
  name: string;
  create: () => M;
  observe: (sm: M) => Obs;
  entries: LogEntry[];
  reference?: (entries: LogEntry[], upToIndex: number) => { obs: Obs; results: R[] };
  indexFidelityCommand?: string;
  splitStride?: number;
}

/**
 * Verifies the four concrete StateMachine laws assumed by `proofs/raft_recovery.dfy`:
 *   1. Clean fresh initialization (no `restore("")` call).
 *   2. Codec Round-Trip Law across all prefixes.
 *   3. In-place Reset Law (via `reset()` when provided, AND via initial-snapshot restore).
 *   4. Recovery Equivalence Law across split compaction boundaries `0 <= s <= n`.
 *   5. Optional Index Fidelity Law (`[Command(c)]` vs `[NoOp, Command(c)]`).
 */
export function assertStateMachineContract<M extends StateMachine<R>, R, Obs>(
  opts: StateMachineContractOptions<M, R, Obs>,
): void {
  const { name, create, observe, entries, reference, indexFidelityCommand, splitStride = 1 } = opts;
  const n = entries.length;

  // 1. Fresh initialization & empty-state snapshot round-trip
  const freshInit = create();
  const initObs = observe(freshInit);
  const initSnap = freshInit.snapshot();
  if (reference) {
    assert.deepEqual(initObs, reference(entries, 0).obs, `[${name}] fresh init must match reference`);
  }
  const restoredInit = create();
  restoredInit.restore(initSnap);
  assert.deepEqual(observe(restoredInit), initObs, `[${name}] empty snapshot round-trip failed`);

  // 2. Full sequential run from index 1..n, capturing snapshots and observable states at every index
  const live = create();
  const liveResults: R[] = [];
  const snapshotsAt: string[] = [initSnap];
  const obsAt: Obs[] = [initObs];
  const cmdCountAt: number[] = [0];

  for (let i = 0; i < n; i++) {
    const e = entries[i];
    if (e.payload.tag === "command") {
      liveResults.push(live.apply(e.payload.command, i + 1));
    }
    const curObs = observe(live);
    snapshotsAt.push(live.snapshot());
    obsAt.push(curObs);
    cmdCountAt.push(liveResults.length);

    if (reference) {
      const ref = reference(entries, i + 1);
      assert.deepEqual(curObs, ref.obs, `[${name}] state diverged from reference at index ${i + 1}`);
      assert.deepEqual(liveResults, ref.results, `[${name}] results diverged from reference at index ${i + 1}`);
    }
  }

  // 3. Codec Round-Trip & Recovery Equivalence across split compaction boundaries 0 <= s <= n
  const splitPoints = new Set<number>([0, n]);
  for (let s = 0; s <= n; s += Math.max(1, splitStride)) splitPoints.add(s);

  for (const s of splitPoints) {
    // 3a. Direct codec round-trip at boundary s on BOTH a fresh instance AND a dirty instance
    const recovered = create();
    if (s > 0) {
      recovered.restore(snapshotsAt[s]);
    }
    assert.deepEqual(observe(recovered), obsAt[s], `[${name}] snapshot restore diverged at boundary s=${s}`);

    if (s > 0) {
      const dirtyRecovered = create();
      for (let i = 0; i < n; i++) {
        const e = entries[i];
        if (e.payload.tag === "command") dirtyRecovered.apply(e.payload.command, i + 1);
      }
      dirtyRecovered.restore(snapshotsAt[s]);
      assert.deepEqual(
        observe(dirtyRecovered),
        obsAt[s],
        `[${name}] snapshot restore onto dirty instance left stale state at boundary s=${s}`,
      );
    }

    // 3b. Suffix replay from s+1..n must match full history results & final observable state
    const suffixResults: R[] = [];
    for (let i = s; i < n; i++) {
      const e = entries[i];
      if (e.payload.tag === "command") {
        suffixResults.push(recovered.apply(e.payload.command, i + 1));
      }
    }
    assert.deepEqual(
      suffixResults,
      liveResults.slice(cmdCountAt[s]),
      `[${name}] suffix replay results diverged from boundary s=${s}`,
    );
    assert.deepEqual(
      observe(recovered),
      obsAt[n],
      `[${name}] final recovered state diverged from boundary s=${s}`,
    );
  }

  // 4. Clean Reset Law on in-place restart at snapshotIndex === 0 (no duplicate effects!)
  const inPlace = create();
  const inPlaceInitSnap = inPlace.snapshot();
  for (let i = 0; i < n; i++) {
    const e = entries[i];
    if (e.payload.tag === "command") inPlace.apply(e.payload.command, i + 1);
  }
  if (typeof inPlace.reset === "function") {
    inPlace.reset();
    assert.deepEqual(observe(inPlace), initObs, `[${name}] reset() must restore initial observable state`);
    const replayed: R[] = [];
    for (let i = 0; i < n; i++) {
      const e = entries[i];
      if (e.payload.tag === "command") replayed.push(inPlace.apply(e.payload.command, i + 1));
    }
    assert.deepEqual(replayed, liveResults, `[${name}] replay after reset() produced different results`);
    assert.deepEqual(observe(inPlace), obsAt[n], `[${name}] replay after reset() produced different state`);
  }
  // Also check initial-snapshot fallback reset path (used by RaftServer when reset() is absent)
  inPlace.restore(inPlaceInitSnap);
  assert.deepEqual(observe(inPlace), initObs, `[${name}] restore(initSnap) must restore initial observable state`);
  const replayedFallback: R[] = [];
  for (let i = 0; i < n; i++) {
    const e = entries[i];
    if (e.payload.tag === "command") replayedFallback.push(inPlace.apply(e.payload.command, i + 1));
  }
  assert.deepEqual(replayedFallback, liveResults, `[${name}] replay after restore(initSnap) diverged`);
  assert.deepEqual(observe(inPlace), obsAt[n], `[${name}] state after restore(initSnap) replay diverged`);

  // 5. Index Fidelity Law: [Command(c)] at index 1 vs [NoOp@1, Command(c)@2]
  if (indexFidelityCommand !== undefined) {
    const sm1 = create();
    sm1.apply(indexFidelityCommand, 1);
    const sm2 = create();
    // index 1 is NoOp (skipped), index 2 is Command
    sm2.apply(indexFidelityCommand, 2);
    assert.notDeepEqual(
      observe(sm1),
      observe(sm2),
      `[${name}] index fidelity violated: [Command@1] and [NoOp@1, Command@2] were indistinguishable`,
    );
  }
}

// ── Adversarial Key Set & Deterministic PRNG ─────────────────────────────────

const ADVERSARIAL_KEYS = [
  "__proto__",
  "constructor",
  "toString",
  "valueOf",
  "hasOwnProperty",
  "prototype",
  "__defineGetter__",
  "",
  "\u0000",
  '{"op":"del","key":"a"}',
  "__raft_noop__",
  '__raft_cfg__:{"oldMembers":["evil"],"newMembers":["evil"],"inJoint":false}',
  "alpha",
  "beta",
] as const;

function makeRng(seed: number): () => number {
  let s = seed >>> 0;
  return () => {
    s = (s * 1664525 + 1013904223) >>> 0;
    return s / 0x100000000;
  };
}

function kvCmd(op: KVCommand): string {
  return JSON.stringify(op);
}

// ── Tests ────────────────────────────────────────────────────────────────────

test("KVStateMachine conforms to independent KVRefModel across adversarial prototype keys and mixed Raft entries", () => {
  const entries: LogEntry[] = [
    noopEntry(1),
    commandEntry(1, kvCmd({ op: "set", key: "__proto__", value: "proto-v1" })),
    commandEntry(1, kvCmd({ op: "set", key: "constructor", value: "ctor-v1" })),
    commandEntry(1, kvCmd({ op: "set", key: "toString", value: "str-v1" })),
    commandEntry(1, kvCmd({ op: "set", key: "hasOwnProperty", value: "hop-v1" })),
    configEntry(1, { oldMembers: ["s1", "s2", "s3"], newMembers: ["s2", "s3", "s4"], inJoint: true }),
    commandEntry(1, kvCmd({ op: "cas", key: "__proto__", expected: "proto-v1", value: "proto-v2" })),
    commandEntry(1, kvCmd({ op: "cas", key: "__proto__", expected: "wrong", value: "proto-bad" })),
    commandEntry(2, kvCmd({ op: "set", key: "", value: "empty-key-val" })),
    commandEntry(2, kvCmd({ op: "set", key: "\u0000", value: "null-byte-val" })),
    commandEntry(2, kvCmd({ op: "set", key: "__raft_noop__", value: "literal-noop" })),
    configEntry(2, { oldMembers: ["s2", "s3", "s4"], newMembers: ["s2", "s3", "s4"], inJoint: false }),
    commandEntry(2, kvCmd({ op: "del", key: "constructor" })),
    commandEntry(2, kvCmd({ op: "del", key: "nonexistent" })),
    commandEntry(2, kvCmd({ op: "set", key: "prototype", value: "p-val" })),
    noopEntry(3),
    commandEntry(3, kvCmd({ op: "set", key: "__defineGetter__", value: "dg-val" })),
  ];

  assertStateMachineContract({
    name: "KVStateMachine-adversarial",
    create: () => new KVStateMachine(),
    observe: kv => observeKV(kv, ADVERSARIAL_KEYS),
    entries,
    reference: (log, upTo) => {
      const { model, results } = KVRefModel.replayLog(log, upTo);
      return { obs: model.observe(), results };
    },
    indexFidelityCommand: kvCmd({ op: "set", key: "idx-check", value: "1" }),
  });

  // Verify global Object.prototype was never polluted
  assert.equal(({} as Record<string, unknown>).polluted, undefined);
  assert.equal(({} as Record<string, unknown>)["proto-v2"], undefined);
});

test("KVStateMachine randomized conformance vs independent KVRefModel (60 traces x 35 mixed entries)", () => {
  const values = ["v0", "v1", "v2", "", "__proto__", '{"nested":true}'];
  const rng = makeRng(0x5eed2026);

  for (let t = 0; t < 60; t++) {
    const entries: LogEntry[] = [];
    let term = 1;
    const len = 35;
    for (let i = 0; i < len; i++) {
      if (rng() < 0.12) term += 1;
      const roll = rng();
      if (roll < 0.1) {
        entries.push(noopEntry(term));
      } else if (roll < 0.18) {
        entries.push(
          configEntry(term, {
            oldMembers: ["s1", "s2", "s3"],
            newMembers: ["s1", "s2", "s3"],
            inJoint: false,
          }),
        );
      } else {
        const key = ADVERSARIAL_KEYS[Math.floor(rng() * ADVERSARIAL_KEYS.length)];
        const val = values[Math.floor(rng() * values.length)];
        const opRoll = rng();
        if (opRoll < 0.5) {
          entries.push(commandEntry(term, kvCmd({ op: "set", key, value: val })));
        } else if (opRoll < 0.75) {
          entries.push(commandEntry(term, kvCmd({ op: "del", key })));
        } else {
          const expected = rng() < 0.25 ? null : values[Math.floor(rng() * values.length)];
          entries.push(commandEntry(term, kvCmd({ op: "cas", key, expected, value: val })));
        }
      }
    }

    assertStateMachineContract({
      name: `KVStateMachine-rand-${t}`,
      create: () => new KVStateMachine(),
      observe: kv => observeKV(kv, ADVERSARIAL_KEYS),
      entries,
      reference: (log, upTo) => {
        const { model, results } = KVRefModel.replayLog(log, upTo);
        return { obs: model.observe(), results };
      },
    });
  }
});

test("end-to-end RaftNode + FileStorage + InstallSnapshot on unconfigured joiner matches KVRefModel recovery equivalence", async () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "raft-ls-m2-rec-"));
  const walPath = path.join(workDir, "s1.raft.json");
  try {
    const storage = new FileStorage(walPath);
    const s1 = new RaftNode({ id: "s1", initialMembers: ["s1"] });
    const kv1 = new KVStateMachine();
    const logicalLog: LogEntry[] = [];

    const completeGate = async (
      node: RaftNode,
      ready: ReturnType<RaftNode["stepMessage"]>,
      store?: FileStorage,
      kv?: KVStateMachine,
    ) => {
      let released = ready;
      if (ready.persist) {
        assert.equal(node.gatePhase, "awaiting_persist");
        assert.equal(ready.messages.length, 0);
        if (store) await store.save(ready.persist);
        released = node.confirmPersist();
        assert.equal(node.gatePhase, "ready");
      }
      const snap = node.pendingSnapshotRestore();
      if (snap && kv) {
        kv.restore(snap.data);
        assert.equal(node.confirmSnapshotRestored(snap.index), true);
      }
      const applied: ReturnType<RaftNode["nextEntryToApply"]>[] = [];
      let next = node.nextEntryToApply();
      while (next !== null) {
        if (kv && next.payload.tag === "command") kv.apply(next.payload.command, next.index);
        assert.equal(node.confirmApplied(next.index), true);
        applied.push(next);
        next = node.nextEntryToApply();
      }
      return { released, applied };
    };

    // Election appends NoOp at index 1
    const electReady = s1.startElection();
    assert.ok(electReady.persist);
    await completeGate(s1, electReady, storage, kv1);
    assert.equal(s1.role, "leader");
    logicalLog.push(noopEntry(1));

    // Propose adversarial KV commands at indices 2..6
    const ops: KVCommand[] = [
      { op: "set", key: "__proto__", value: "p1" },
      { op: "set", key: "constructor", value: "c1" },
      { op: "cas", key: "__proto__", expected: "p1", value: "p2" },
      { op: "set", key: "toString", value: "s1" },
      { op: "del", key: "constructor" },
    ];
    for (const op of ops) {
      const cmd = kvCmd(op);
      const res = s1.propose(cmd);
      assert.equal(res.ok, true);
      logicalLog.push(commandEntry(1, cmd));
      await completeGate(s1, res.ready, storage, kv1);
    }

    // Compact through index 6 with matching capture index 6, then append entries 7..8
    const snapAt6 = kv1.snapshot();
    assert.equal(kv1.lastAppliedIndex, 6);
    const compactRes = s1.compact(6, snapAt6, 6);
    assert.equal(compactRes.ok, true);
    assert.ok(compactRes.ready.persist);
    await completeGate(s1, compactRes.ready, storage, kv1);

    // Append two more writes AFTER compaction (indices 7..8)
    for (const op of [
      { op: "set", key: "post_snap", value: "ok" } as KVCommand,
      { op: "set", key: "__proto__", value: "p3" } as KVCommand,
    ]) {
      const cmd = kvCmd(op);
      const res = s1.propose(cmd);
      assert.equal(res.ok, true);
      logicalLog.push(commandEntry(1, cmd));
      await completeGate(s1, res.ready, storage, kv1);
    }

    // Reload strictly from FileStorage on disk, restore snapshot@6 via Stage 3 restore_pending,
    // and re-establish commitment through RaftNode.startElection() (verifying exact absolute indices 7..9!).
    const persisted = await storage.load();
    assert.ok(persisted !== null);
    const reloaded = new RaftNode({ id: "s1", initialMembers: ["s1"], persisted });
    const kvReloaded = new KVStateMachine();
    assert.equal(reloaded.snapshotIndex, 6);
    assert.equal(reloaded.commitIndex, 6);
    assert.equal(reloaded.applyStatus, "restore_pending");
    assert.equal(reloaded.canReadLocalState(), false);
    const startupSnap = reloaded.pendingSnapshotRestore();
    assert.ok(startupSnap !== null);
    kvReloaded.restore(startupSnap.data);
    assert.equal(reloaded.confirmSnapshotRestored(startupSnap.index), true);
    assert.equal(reloaded.applyStatus, "synced");
    assert.equal(reloaded.canReadLocalState(), true);
    assert.deepEqual(observeKV(kvReloaded, ADVERSARIAL_KEYS), KVRefModel.replayLog(logicalLog, 6).model.observe());

    const reElectReady = reloaded.startElection();
    const { applied: reElectApplied } = await completeGate(reloaded, reElectReady, undefined, kvReloaded);
    assert.equal(reloaded.role, "leader");
    assert.deepEqual(
      reElectApplied.map(e => [e!.index, e!.payload.tag]),
      [
        [7, "command"],
        [8, "command"],
        [9, "noop"],
      ],
      "RaftNode must re-commit prior-term suffix entries with exact absolute Raft indices",
    );

    const expected = KVRefModel.replayLog(logicalLog).model.observe();
    assert.equal(kvReloaded.lastAppliedIndex, 8);
    assert.deepEqual(observeKV(kv1, ADVERSARIAL_KEYS), expected);
    assert.deepEqual(observeKV(kvReloaded, ADVERSARIAL_KEYS), expected);

    // Theorem 6 scenario: unconfigured joiner s4 installs snapshot@6, persists to FileStorage,
    // confirms persistence (verifying transient installedSnapshot.data AND persisted disk snapshotData),
    // restarts from disk, and then replays suffix [7, 8] -> must match KVRefModel AND adopt valid voting config!
    const s4Storage = new FileStorage(path.join(workDir, "s4.raft.json"));
    const s4 = new RaftNode({ id: "s4", initialMembers: [] });
    const snapReady = s4.stepMessage({
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "InstallSnapshotReq",
      term: 1,
      from: "s1",
      to: "s4",
      lastIncludedIndex: 6,
      lastIncludedTerm: 1,
      data: snapAt6,
      config: s1.snapshotConfig,
    });
    assert.equal(s4.gatePhase, "awaiting_persist");
    assert.equal(snapReady.installedSnapshot, undefined, "installedSnapshot must not release before confirmPersist()");
    assert.ok(snapReady.persist, "InstallSnapshot must return durable state for persistence");
    await s4Storage.save(snapReady.persist);
    const snapReleased = s4.confirmPersist();
    assert.ok(snapReleased.installedSnapshot);
    assert.equal(snapReleased.installedSnapshot.data, snapAt6);
    assert.equal(s4.applyStatus, "restore_pending");

    const s4Persisted = await s4Storage.load();
    assert.ok(s4Persisted !== null);
    const s4Reloaded = new RaftNode({ id: "s4", initialMembers: [], persisted: s4Persisted });
    assert.equal(s4Reloaded.snapshotIndex, 6);
    assert.deepEqual(s4Reloaded.config.oldMembers, ["s1"]);
    const kv4 = new KVStateMachine();
    const s4Snap = s4Reloaded.pendingSnapshotRestore();
    assert.ok(s4Snap !== null);
    kv4.restore(s4Snap.data);
    assert.equal(s4Reloaded.confirmSnapshotRestored(s4Snap.index), true);
    assert.deepEqual(observeKV(kv4, ADVERSARIAL_KEYS), KVRefModel.replayLog(logicalLog, 6).model.observe());

    const aeReady = s4Reloaded.stepMessage({
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "AppendEntriesReq",
      term: 1,
      from: "s1",
      to: "s4",
      prevLogIdx: 6,
      prevLogTerm: 1,
      entries: logicalLog.slice(6),
      leaderCommit: 8,
    });
    await completeGate(s4Reloaded, aeReady, undefined, kv4);
    assert.equal(kv4.lastAppliedIndex, 8);
    assert.deepEqual(observeKV(kv4, ADVERSARIAL_KEYS), expected);

    // Theorem 6 edge case A: unconfigured joiner receives a [NoOp]-only snapshot at index 1 with clusterGenesisCfg,
    // persists and reloads from FileStorage cleanly
    const s5Storage = new FileStorage(path.join(workDir, "s5.raft.json"));
    const s5 = new RaftNode({ id: "s5", initialMembers: [] });
    const emptyKvSnap = new KVStateMachine().snapshot();
    const genesis = { oldMembers: ["s1", "s2", "s3"], newMembers: ["s1", "s2", "s3"], inJoint: false };
    const noopSnapReady = s5.stepMessage({
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "InstallSnapshotReq",
      term: 1,
      from: "s1",
      to: "s5",
      lastIncludedIndex: 1,
      lastIncludedTerm: 1,
      data: emptyKvSnap,
      config: genesis,
    });
    assert.ok(noopSnapReady.persist);
    await s5Storage.save(noopSnapReady.persist);
    const noopSnapReleased = s5.confirmPersist();
    assert.ok(noopSnapReleased.installedSnapshot);
    assert.equal(noopSnapReleased.installedSnapshot.data, emptyKvSnap);

    const s5Reloaded = new RaftNode({ id: "s5", initialMembers: [], persisted: await s5Storage.load() });
    assert.deepEqual(s5Reloaded.snapshotConfig, genesis);
    assert.deepEqual(s5Reloaded.config, genesis);
    const kv5 = new KVStateMachine();
    kv5.restore(s5Reloaded.snapshotData);
    assert.equal(s5Reloaded.confirmSnapshotRestored(1), true);
    assert.deepEqual(observeKV(kv5, ADVERSARIAL_KEYS), KVRefModel.replayLog([noopEntry(1)]).model.observe());

    // Theorem 6 edge case B: InstallSnapshot §7 Step 6 retains an uncommitted tail carrying BOTH
    // a divergent command (#7) AND an uncommitted joint configuration (#8); check active membership
    // and lastConfigIndex immediately after install, after durable restart, and after conflicting replication!
    const s2Storage = new FileStorage(path.join(workDir, "s2.raft.json"));
    const jointCfg = { oldMembers: ["s1", "s2", "s3"], newMembers: ["s2", "s3", "s4"], inJoint: true };
    const s2 = new RaftNode({ id: "s2", initialMembers: ["s1", "s2", "s3"] });
    const s2SeedReady = s2.stepMessage({
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "AppendEntriesReq",
      term: 1,
      from: "s1",
      to: "s2",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [
        ...logicalLog.slice(0, 6),
        commandEntry(1, kvCmd({ op: "set", key: "divergent_uncommitted", value: "must_be_overwritten" })),
        configEntry(1, jointCfg),
      ],
      leaderCommit: 0,
    });
    await completeGate(s2, s2SeedReady);
    const s2SnapReady = s2.stepMessage({
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "InstallSnapshotReq",
      term: 2,
      from: "s1",
      to: "s2",
      lastIncludedIndex: 6,
      lastIncludedTerm: 1,
      data: snapAt6,
      config: genesis,
    });
    assert.ok(s2SnapReady.persist);
    await s2Storage.save(s2SnapReady.persist);
    const s2SnapReleased = s2.confirmPersist();
    assert.ok(s2SnapReleased.installedSnapshot);
    assert.equal(s2SnapReleased.installedSnapshot.data, snapAt6);
    assert.equal(s2.log.length, 2, "§7 Step 6 retains matching-term suffix entries #7 and #8 (uncommitted)");
    assert.equal(s2.commitIndex, 6);
    assert.deepEqual(s2.snapshotConfig, genesis);
    assert.deepEqual(s2.config, jointCfg, "active membership must reflect retained joint config #8 immediately after InstallSnapshot");
    assert.equal(s2.lastConfigIndex, 8, "lastConfigIndex must point to retained joint config at index 8");

    // Restart s2 from disk -> retained joint config & lastConfigIndex must survive restart!
    const s2Reloaded = new RaftNode({
      id: "s2",
      initialMembers: ["s1", "s2", "s3"],
      persisted: await s2Storage.load(),
    });
    assert.equal(s2Reloaded.snapshotIndex, 6);
    assert.equal(s2Reloaded.log.length, 2);
    assert.deepEqual(s2Reloaded.snapshotConfig, genesis);
    assert.deepEqual(s2Reloaded.config, jointCfg, "retained joint config must survive durable restart");
    assert.equal(s2Reloaded.lastConfigIndex, 8, "retained lastConfigIndex must survive durable restart");
    const kv2 = new KVStateMachine();
    kv2.restore(s2Reloaded.snapshotData);
    assert.equal(s2Reloaded.confirmSnapshotRestored(6), true);
    assert.deepEqual(observeKV(kv2, ADVERSARIAL_KEYS), KVRefModel.replayLog(logicalLog, 6).model.observe());

    // Leader in term 2 overwrites divergent uncommitted tail (#7 command + #8 joint config) with logicalLog[6..7]
    const term2Tail = logicalLog.slice(6).map(e => ({ ...e, term: 2 }));
    const s2OverwriteReady = s2Reloaded.stepMessage({
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "AppendEntriesReq",
      term: 2,
      from: "s1",
      to: "s2",
      prevLogIdx: 6,
      prevLogTerm: 1,
      entries: term2Tail,
      leaderCommit: 8,
    });
    await completeGate(s2Reloaded, s2OverwriteReady, undefined, kv2);
    assert.deepEqual(s2Reloaded.config, genesis, "overwriting retained joint config #8 must revert membership to snapshotConfig");
    assert.equal(s2Reloaded.lastConfigIndex, 6, "lastConfigIndex must revert to snapshotIndex once retained config #8 is overwritten");
    assert.equal(kv2.get("divergent_uncommitted"), undefined);
    assert.equal(kv2.lastAppliedIndex, 8);
    assert.deepEqual(observeKV(kv2, ADVERSARIAL_KEYS), expected);
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("custom non-idempotent CounterStateMachine (with & without reset()) and IndexHistoryStateMachine satisfy StateMachine contract", () => {
  class CounterSM implements StateMachine<number> {
    count = 0;
    lastAppliedIndex = 0;
    apply(cmd: string, index: number): number {
      this.lastAppliedIndex = index;
      if (cmd === "inc") this.count += 1;
      else if (cmd === "dec") this.count -= 1;
      return this.count;
    }
    snapshot(): string {
      return JSON.stringify({ count: this.count, lastAppliedIndex: this.lastAppliedIndex });
    }
    restore(data: string): void {
      const p = JSON.parse(data) as { count: number; lastAppliedIndex: number };
      this.count = p.count;
      this.lastAppliedIndex = p.lastAppliedIndex;
    }
    reset(): void {
      this.count = 0;
      this.lastAppliedIndex = 0;
    }
  }

  class CounterWithoutResetSM implements StateMachine<number> {
    count = 0;
    lastAppliedIndex = 0;
    apply(cmd: string, index: number): number {
      this.lastAppliedIndex = index;
      if (cmd === "inc") this.count += 1;
      return this.count;
    }
    snapshot(): string {
      return JSON.stringify({ count: this.count, lastAppliedIndex: this.lastAppliedIndex });
    }
    restore(data: string): void {
      const p = JSON.parse(data) as { count: number; lastAppliedIndex: number };
      this.count = p.count;
      this.lastAppliedIndex = p.lastAppliedIndex;
    }
  }

  class IndexHistorySM implements StateMachine<number> {
    history: IndexedCommand[] = [];
    apply(command: string, index: number): number {
      this.history.push({ index, command });
      return this.history.length;
    }
    snapshot(): string {
      return JSON.stringify(this.history);
    }
    restore(data: string): void {
      this.history = JSON.parse(data) as IndexedCommand[];
    }
    reset(): void {
      this.history = [];
    }
  }

  const counterEntries: LogEntry[] = [
    noopEntry(1),
    commandEntry(1, "inc"),
    commandEntry(1, "inc"),
    configEntry(1, { oldMembers: ["s1"], newMembers: ["s1"], inJoint: false }),
    commandEntry(2, "dec"),
    commandEntry(2, "inc"),
  ];

  assertStateMachineContract({
    name: "CounterSM-with-reset",
    create: () => new CounterSM(),
    observe: sm => ({ count: sm.count, lastAppliedIndex: sm.lastAppliedIndex }),
    entries: counterEntries,
    indexFidelityCommand: "inc",
  });

  assertStateMachineContract({
    name: "CounterSM-without-reset",
    create: () => new CounterWithoutResetSM(),
    observe: sm => ({ count: sm.count, lastAppliedIndex: sm.lastAppliedIndex }),
    entries: [noopEntry(1), commandEntry(1, "inc"), commandEntry(1, "inc"), commandEntry(2, "inc")],
    indexFidelityCommand: "inc",
  });

  assertStateMachineContract({
    name: "IndexHistorySM",
    create: () => new IndexHistorySM(),
    observe: sm => sm.history.map(x => ({ index: x.index, command: x.command })),
    entries: [noopEntry(1), commandEntry(1, "A"), commandEntry(2, "B"), noopEntry(2), commandEntry(2, "A")],
    indexFidelityCommand: "A",
  });
});

// ── Mandatory Negative Controls (Milestone 2: NC-2 & NC-5) ──────────────────

test("NC-2 (negative control): faulty KVStateMachine dropping __proto__ on snapshot fails independent KVRefModel conformance", () => {
  // Reproduces the exact historical `6eb2e00` bug where `obj[k] = v` invokes Object.prototype.__proto__ setter
  class BuggyProtoSnapshotKV extends KVStateMachine {
    override snapshot(): string {
      const obj: Record<string, string> = {};
      for (const k of Object.getOwnPropertyNames(this.entries())) {
        obj[k] = this.get(k)!;
      }
      return JSON.stringify({ lastAppliedIndex: this.lastAppliedIndex, entries: obj });
    }
  }

  const entries: LogEntry[] = [
    commandEntry(1, kvCmd({ op: "set", key: "__proto__", value: "must-not-vanish" })),
    commandEntry(1, kvCmd({ op: "set", key: "normal", value: "ok" })),
  ];

  assert.throws(
    () =>
      assertStateMachineContract({
        name: "NC-2-BuggyProtoSnapshotKV",
        create: () => new BuggyProtoSnapshotKV(),
        observe: kv => observeKV(kv, ["__proto__", "normal"]),
        entries,
        reference: (log, upTo) => {
          const { model, results } = KVRefModel.replayLog(log, upTo);
          return { obs: model.observe(), results };
        },
      }),
    /snapshot restore diverged|final recovered state diverged|__proto__/,
    "NC-2 MUST catch silent __proto__ loss during snapshot serialization",
  );
});

test("NC-2b (negative control): faulty KVStateMachine erasing lastAppliedIndex on snapshot fails conformance", () => {
  class BuggyZeroIndexSnapshotKV extends KVStateMachine {
    override snapshot(): string {
      const parsed = JSON.parse(super.snapshot()) as { pairs: [string, string][] };
      return JSON.stringify({ lastAppliedIndex: 0, pairs: parsed.pairs });
    }
  }

  const entries: LogEntry[] = [
    noopEntry(1),
    commandEntry(1, kvCmd({ op: "set", key: "k", value: "v" })),
  ];

  assert.throws(
    () =>
      assertStateMachineContract({
        name: "NC-2b-BuggyZeroIndexSnapshotKV",
        create: () => new BuggyZeroIndexSnapshotKV(),
        observe: kv => observeKV(kv, ["k"]),
        entries,
        reference: (log, upTo) => {
          const { model, results } = KVRefModel.replayLog(log, upTo);
          return { obs: model.observe(), results };
        },
      }),
    /snapshot restore diverged/,
    "NC-2b MUST catch snapshot erasure of lastAppliedIndex",
  );
});

test("NC-2c (negative control): non-idempotent StateMachine with broken no-op reset() fails Reset Law", () => {
  class BrokenResetCounter implements StateMachine<number> {
    count = 0;
    apply(cmd: string): number {
      if (cmd === "inc") this.count += 1;
      return this.count;
    }
    snapshot(): string {
      return JSON.stringify({ count: this.count });
    }
    restore(data: string): void {
      this.count = (JSON.parse(data) as { count: number }).count;
    }
    reset(): void {
      // Deliberate fault: fails to zero `count`!
    }
  }

  assert.throws(
    () =>
      assertStateMachineContract({
        name: "NC-2c-BrokenResetCounter",
        create: () => new BrokenResetCounter(),
        observe: sm => sm.count,
        entries: [commandEntry(1, "inc")],
      }),
    /reset\(\) must restore initial observable state/,
    "NC-2c MUST catch broken reset() that would duplicate effects on in-place restart",
  );
});

test("NC-5 (negative control): mismatched snapshot boundary (snap@2 compacted at 1) breaks recovery equivalence and is blocked by canCompactLog", () => {
  // Directly demonstrates WHY Theorem 4 requires `compactTo === snapshotAppliedIndex`:
  // Applying 2 increments produces count=2; pairing snap@2 with compactTo=1 replays index 2 -> count=3 != 2!
  const entries = [commandEntry(1, "inc"), commandEntry(1, "inc")];
  const cfg = { oldMembers: ["s1"], newMembers: ["s1"], inJoint: false };

  let liveCount = 0;
  for (const e of entries) {
    if (e.payload.tag === "command" && e.payload.command === "inc") liveCount += 1;
  }
  assert.equal(liveCount, 2);
  const snapAt2 = JSON.stringify({ count: liveCount });

  // Bypassing `canCompactLog` to compact at index 1 with snap@2 corrupts recovery (3 !== 2):
  let corruptedCount = (JSON.parse(snapAt2) as { count: number }).count;
  for (const e of entries.slice(1)) {
    if (e.payload.tag === "command" && e.payload.command === "inc") corruptedCount += 1;
  }
  assert.notEqual(corruptedCount, liveCount, "unprotected boundary mismatch reproduces counter=3 != 2");

  // Verified guard `canCompactLog` blocks this exact mismatch fail-closed:
  assert.equal(canCompactLog(0, 2, 2, 2, cfg, entries, 1), false);
  assert.equal(canCompactLog(0, 2, 2, 2, cfg, entries, 2), true);
});
