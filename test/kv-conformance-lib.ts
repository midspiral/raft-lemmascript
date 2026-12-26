/**
 * Shared independent `KVRefModel` oracle & reusable `assertStateMachineContract`
 * harness (used by both `test/state-machine-conformance.test.ts` and
 * `test/negative-controls.test.ts` without triggering duplicate test registration).
 */

import assert from "node:assert/strict";
import { KVStateMachine, type KVCommand, type StateMachine } from "../src/kv";
import type { LogEntry } from "../src/raft";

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

export interface StateMachineContractOptions<M extends StateMachine<R>, R, Obs> {
  name: string;
  create: () => M;
  observe: (sm: M) => Obs;
  entries: LogEntry[];
  reference?: (entries: LogEntry[], upToIndex: number) => { obs: Obs; results: R[] };
  indexFidelityCommand?: string;
  splitStride?: number;
}

export function assertStateMachineContract<M extends StateMachine<R>, R, Obs>(
  opts: StateMachineContractOptions<M, R, Obs>,
): void {
  const { name, create, observe, entries, reference, indexFidelityCommand, splitStride = 1 } = opts;
  const n = entries.length;

  const freshInit = create();
  const initObs = observe(freshInit);
  const initSnap = freshInit.snapshot();
  if (reference) {
    assert.deepEqual(initObs, reference(entries, 0).obs, `[${name}] fresh init must match reference`);
  }
  const restoredInit = create();
  restoredInit.restore(initSnap);
  assert.deepEqual(observe(restoredInit), initObs, `[${name}] empty snapshot round-trip failed`);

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

  const splitPoints = new Set<number>([0, n]);
  for (let s = 0; s <= n; s += Math.max(1, splitStride)) splitPoints.add(s);

  for (const s of splitPoints) {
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
  inPlace.restore(inPlaceInitSnap);
  assert.deepEqual(observe(inPlace), initObs, `[${name}] restore(initSnap) must restore initial observable state`);
  const replayedFallback: R[] = [];
  for (let i = 0; i < n; i++) {
    const e = entries[i];
    if (e.payload.tag === "command") replayedFallback.push(inPlace.apply(e.payload.command, i + 1));
  }
  assert.deepEqual(replayedFallback, liveResults, `[${name}] replay after restore(initSnap) diverged`);
  assert.deepEqual(observe(inPlace), obsAt[n], `[${name}] state after restore(initSnap) replay diverged`);

  if (indexFidelityCommand !== undefined) {
    const sm1 = create();
    sm1.apply(indexFidelityCommand, 1);
    const sm2 = create();
    sm2.apply(indexFidelityCommand, 2);
    assert.notDeepEqual(
      observe(sm1),
      observe(sm2),
      `[${name}] index fidelity violated: [Command@1] and [NoOp@1, Command@2] were indistinguishable`,
    );
  }
}

export const ADVERSARIAL_KEYS = [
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

export function kvCmd(op: KVCommand): string {
  return JSON.stringify(op);
}
