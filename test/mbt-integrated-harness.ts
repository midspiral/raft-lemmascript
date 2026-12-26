/**
 * Reusable zero-reconstruction `quint-connect` MBT harness replaying
 * `specs/raft_integrated.qnt` directly against 4 real `RaftNode` instances,
 * fault-injectable storage (pre-rename & post-rename persistence failures),
 * and non-idempotent index-sensitive `HistoryStateMachine`s (tested both with
 * and without an optional `reset()` method).
 *
 * Every delivered `RVReq`, `RVResp`, `AEReq`, `AEResp`, `SnapReq`, and
 * `SnapResp` is pulled verbatim from the real `RaftNode`s' emitted message
 * sets — zero synthetic RPC reconstruction.
 *
 * Also supports targeted fault hooks (`mutateEmittedMessage`,
 * `leakPrePersistMessages`, `skipRestartReset`) so `test/negative-controls.test.ts`
 * can prove that real historical bugs (NC-1b, NC-3, NC-4) fail integrated MBT.
 */

import assert from "node:assert/strict";
import { existsSync } from "node:fs";
import { delimiter, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { RPC_PROTOCOL_VERSION, cloneEntry } from "../src/codec";
import type { StateMachine } from "../src/kv";
import { RaftNode, type NodeReady, type RaftMessage } from "../src/node";
import type { ClusterConfig, EntryPayload, IndexedCommand, LogEntry } from "../src/raft";
import { clonePersistedState, type PersistedState } from "../src/storage-memory";

const localBin = resolve("node_modules/.bin");
if (existsSync(localBin) && !(process.env.PATH || "").includes(localBin)) {
  process.env.PATH = `${localBin}${delimiter}${process.env.PATH || ""}`;
}

async function loadConnect() {
  for (const dir of [
    process.env.LEMMASCRIPT_QUINT_ROOT,
    ".tooling/lemmascript-quint",
    "../lemmascript-quint",
  ].filter(Boolean) as string[]) {
    const local = resolve(dir, "dist/connect.js");
    if (existsSync(local)) return await import(pathToFileURL(local).href);
  }
  const pkg = "lemmascript-quint/connect";
  return await import(pkg);
}

const NODE_IDS = ["s1", "s2", "s3", "s4"] as const;
const C_OLD = new Set(["s1", "s2", "s3"]);
const C_OLD_LIST = ["s1", "s2", "s3"];

export type RVReqMsg = Extract<RaftMessage, { type: "RequestVoteReq" }>;
export type RVRespMsg = Extract<RaftMessage, { type: "RequestVoteResp" }>;
export type AEReqMsg = Extract<RaftMessage, { type: "AppendEntriesReq" }>;
export type AERespMsg = Extract<RaftMessage, { type: "AppendEntriesResp" }>;
export type SnapReqMsg = Extract<RaftMessage, { type: "InstallSnapshotReq" }>;
export type SnapRespMsg = Extract<RaftMessage, { type: "InstallSnapshotResp" }>;

/** Non-idempotent, index-sensitive StateMachine with strict JSON codec (throws on `""`). */
class HistoryStateMachineBase implements StateMachine<number> {
  history: IndexedCommand[] = [];

  apply(command: string, index: number): number {
    this.history.push({ index, command });
    return this.history.length;
  }

  snapshot(): string {
    return JSON.stringify(this.history);
  }

  restore(data: string): void {
    const parsed = JSON.parse(data) as unknown;
    if (!Array.isArray(parsed)) throw new Error("HistoryStateMachine.restore expects JSON array");
    this.history = parsed.map(item => {
      const rec = item as { index: unknown; command: unknown };
      if (typeof rec.index !== "number" || typeof rec.command !== "string") {
        throw new Error("Invalid IndexedCommand in HistoryStateMachine snapshot");
      }
      return { index: rec.index, command: rec.command };
    });
  }

  injectDirtyMutation(): void {
    this.history.push({ index: -999, command: "__DIRTY_UNRECOVERED__" });
  }
}

class HistoryStateMachineWithReset extends HistoryStateMachineBase {
  reset(): void {
    this.history = [];
  }
}

/** Fault-injectable in-memory disk modeling pre-rename and post-rename persistence outcomes. */
class FaultDisk {
  private state: PersistedState | null = null;

  load(): PersistedState | null {
    return this.state ? clonePersistedState(this.state) : null;
  }

  write(next: PersistedState): void {
    this.state = clonePersistedState(next);
  }
}

interface PendingClientProp {
  index: number;
  term: number;
  command: string;
}

export interface IntegratedMBTOptions {
  nTraces?: number;
  maxSteps?: number;
  seed?: string;
  /** Enforce coverage of all protocol & fault actions (default: true). */
  checkRequiredActions?: boolean;
  /** Optional negative-control hook: mutate every emitted RPC before inserting into network bags (NC-1b). */
  mutateEmittedMessage?: (msg: RaftMessage) => RaftMessage;
  /** Optional negative-control hook: leak an unauthorized pre-persist AppendEntriesResp (NC-3). */
  leakPrePersistMessages?: boolean;
  /** Optional negative-control hook: skip state-machine reset on snapshotIndex===0 restart (NC-4). */
  skipRestartReset?: boolean;
}

export interface IntegratedMBTStats {
  tracesReplayed: number;
  totalSteps: number;
  actionCounts: Record<string, number>;
  rpcEmitted: {
    rvReqs: number;
    rvResps: number;
    aeReqs: number;
    aeResps: number;
    snapReqs: number;
    snapResps: number;
  };
  persistedReleases: number;
  immediateReleases: number;
  persistFailsOld: number;
  persistFailsNew: number;
  crashesBeforeConfirm: number;
  failApplies: number;
  snapshotRestores: number;
  appliedEntries: number;
  ackedWrites: number;
}

function getVar(s: Record<string, unknown>, name: string): unknown {
  return s[name] ?? s[`raft_integrated::${name}`];
}

function toNum(v: unknown): number {
  return typeof v === "bigint" ? Number(v) : Number(v);
}

function decodePayload(raw: Record<string, unknown>): EntryPayload {
  if (raw.tag === "Command") {
    const v = raw.value as Record<string, unknown>;
    return { tag: "command", command: String(v.command) };
  }
  if (raw.tag === "Config") {
    const v = raw.value as Record<string, unknown>;
    return {
      tag: "config",
      oldMembers: (v.oldMembers as unknown[]).map(String),
      newMembers: (v.newMembers as unknown[]).map(String),
      inJoint: Boolean(v.inJoint),
    };
  }
  if (raw.tag === "Noop") {
    return { tag: "noop" };
  }
  throw new Error(`Unexpected Quint EntryPayload: ${JSON.stringify(raw)}`);
}

function decodeHistory(raw: unknown): IndexedCommand[] {
  return (raw as Record<string, unknown>[]).map(ic => ({
    index: toNum(ic.index),
    command: String(ic.command),
  }));
}

function decodeConfig(raw: Record<string, unknown>): ClusterConfig {
  return {
    oldMembers: (raw.oldMembers as unknown[]).map(String),
    newMembers: (raw.newMembers as unknown[]).map(String),
    inJoint: Boolean(raw.inJoint),
  };
}

function projectPayload(p: EntryPayload): unknown {
  if (p.tag === "command") return { tag: "Command", value: { command: p.command } };
  if (p.tag === "config") {
    return {
      tag: "Config",
      value: {
        oldMembers: [...p.oldMembers],
        newMembers: [...p.newMembers],
        inJoint: p.inJoint,
      },
    };
  }
  return { tag: "Noop", value: [] };
}

function projectLogEntry(e: LogEntry): unknown {
  return { term: BigInt(e.term), payload: projectPayload(e.payload) };
}

function projectConfig(c: ClusterConfig): unknown {
  return {
    oldMembers: [...c.oldMembers],
    newMembers: [...c.newMembers],
    inJoint: c.inJoint,
  };
}

function projectHistory(hist: IndexedCommand[]): unknown[] {
  return hist.map(ic => ({ index: BigInt(ic.index), command: ic.command }));
}

function parseSnapshotHistory(snapshotIndex: number, snapshotData: string): IndexedCommand[] {
  if (snapshotIndex === 0) {
    assert.equal(snapshotData, "", "uncompacted snapshotData must be empty string");
    return [];
  }
  const parsed = JSON.parse(snapshotData) as IndexedCommand[];
  assert.ok(Array.isArray(parsed), "compacted snapshotData must decode to IndexedCommand[]");
  return parsed;
}

function payloadKey(p: EntryPayload): string {
  if (p.tag === "noop") return "N";
  if (p.tag === "command") return `C:${p.command}`;
  return `G:${p.inJoint}:${p.oldMembers.join(",")}|${p.newMembers.join(",")}`;
}

function entriesKey(entries: LogEntry[]): string {
  return entries.map(e => `${e.term}/${payloadKey(e.payload)}`).join(";");
}

function configKey(c: ClusterConfig): string {
  return `${c.inJoint}:${c.oldMembers.join(",")}|${c.newMembers.join(",")}`;
}

function historyKey(h: IndexedCommand[]): string {
  return h.map(ic => `${ic.index}:${ic.command}`).join(";");
}

function rvReqKey(term: number, from: string, to: string, lastLogIdx: number, lastLogTerm: number): string {
  return `${term}:${from}:${to}:${lastLogIdx}:${lastLogTerm}`;
}

function rvRespKey(term: number, from: string, to: string, granted: boolean): string {
  return `${term}:${from}:${to}:${granted}`;
}

function aeReqKey(
  term: number,
  from: string,
  to: string,
  prevLogIdx: number,
  prevLogTerm: number,
  entries: LogEntry[],
  leaderCommit: number,
): string {
  return `${term}:${from}:${to}:${prevLogIdx}:${prevLogTerm}:${leaderCommit}:[${entriesKey(entries)}]`;
}

function aeRespKey(
  term: number,
  from: string,
  to: string,
  success: boolean,
  matchIdx: number,
  conflictTerm: number,
  conflictIndex: number,
): string {
  return `${term}:${from}:${to}:${success}:${matchIdx}:${conflictTerm}:${conflictIndex}`;
}

function snapReqKey(
  term: number,
  from: string,
  to: string,
  lastIncludedIndex: number,
  lastIncludedTerm: number,
  snapHistory: IndexedCommand[],
  config: ClusterConfig,
): string {
  return `${term}:${from}:${to}:${lastIncludedIndex}:${lastIncludedTerm}:[${historyKey(snapHistory)}]:${configKey(config)}`;
}

function snapRespKey(term: number, from: string, to: string, success: boolean, matchIdx: number): string {
  return `${term}:${from}:${to}:${success}:${matchIdx}`;
}

function projectDurable(d: {
  currentTerm: number;
  votedFor: string;
  snapshotIndex: number;
  snapshotTerm: number;
  snapshotData: string;
  snapshotConfig: ClusterConfig;
  log: LogEntry[];
}) {
  return {
    currentTerm: BigInt(d.currentTerm),
    votedFor: d.votedFor,
    snapshotIndex: BigInt(d.snapshotIndex),
    snapshotTerm: BigInt(d.snapshotTerm),
    snapshotData: d.snapshotIndex === 0 ? "" : "snap",
    snapshotConfig: projectConfig(d.snapshotConfig),
    log: d.log.map(projectLogEntry),
  };
}

function mapNumToBigInt(m: Map<string, number>): Map<string, bigint> {
  const out = new Map<string, bigint>();
  for (const [k, v] of m.entries()) out.set(k, BigInt(v));
  return out;
}

export const REQUIRED_INTEGRATED_ACTIONS = [
  "init",
  "timeout",
  "persistOk",
  "persistFail",
  "crashBeforeConfirm",
  "crashAndRecover",
  "deliverRVReq",
  "deliverRVResp",
  "proposeCmd",
  "proposeConfig",
  "sendReplication",
  "deliverAEReq",
  "deliverAEResp",
  "deliverSnapReq",
  "deliverSnapResp",
  "restoreSnapshot",
  "applyNext",
  "failApply",
  "compact",
];

export function emptyIntegratedStats(): IntegratedMBTStats {
  return {
    tracesReplayed: 0,
    totalSteps: 0,
    actionCounts: {},
    rpcEmitted: { rvReqs: 0, rvResps: 0, aeReqs: 0, aeResps: 0, snapReqs: 0, snapResps: 0 },
    persistedReleases: 0,
    immediateReleases: 0,
    persistFailsOld: 0,
    persistFailsNew: 0,
    crashesBeforeConfirm: 0,
    failApplies: 0,
    snapshotRestores: 0,
    appliedEntries: 0,
    ackedWrites: 0,
  };
}

export function createIntegratedDriver(
  options: IntegratedMBTOptions = {},
  stats: IntegratedMBTStats = emptyIntegratedStats(),
) {
      const nodes = new Map<string, RaftNode>();
      const disks = new Map<string, FaultDisk>();
      const pendingPersists = new Map<string, PersistedState | null>();
      const sms = new Map<string, HistoryStateMachineBase>();
      const initialSmSnapshots = new Map<string, string>();
      const pendingProps = new Map<string, Map<number, PendingClientProp>>();
      const ackedWrites = new Map<string, { index: number; term: number; command: string }>();

      // Strictly populated ONLY from actual `RaftNode` emissions — zero synthetic reconstruction!
      const emittedRVReqs = new Map<string, RVReqMsg>();
      const emittedRVResps = new Map<string, RVRespMsg>();
      const emittedAEReqs = new Map<string, AEReqMsg>();
      const emittedAEResps = new Map<string, AERespMsg>();
      const emittedSnapReqs = new Map<string, SnapReqMsg>();
      const emittedSnapResps = new Map<string, SnapRespMsg>();

      function initialMembersFor(id: string): string[] {
        return C_OLD.has(id) ? [...C_OLD_LIST] : [];
      }

      function makeNode(id: string, persisted?: PersistedState | null): RaftNode {
        return new RaftNode({
          id,
          initialMembers: initialMembersFor(id),
          persisted: persisted ?? null,
          appendNoOpOnElection: true,
          preVote: false,
          autoAdvanceCommit: true,
        });
      }

      function initAll() {
        nodes.clear();
        disks.clear();
        pendingPersists.clear();
        sms.clear();
        initialSmSnapshots.clear();
        pendingProps.clear();
        ackedWrites.clear();
        emittedRVReqs.clear();
        emittedRVResps.clear();
        emittedAEReqs.clear();
        emittedAEResps.clear();
        emittedSnapReqs.clear();
        emittedSnapResps.clear();

        for (const id of NODE_IDS) {
          nodes.set(id, makeNode(id));
          disks.set(id, new FaultDisk());
          pendingPersists.set(id, null);
          // Test BOTH with reset() (s1, s3) and without reset() (s2, s4)!
          const sm =
            id === "s1" || id === "s3"
              ? new HistoryStateMachineWithReset()
              : new HistoryStateMachineBase();
          sms.set(id, sm);
          initialSmSnapshots.set(id, sm.snapshot());
          pendingProps.set(id, new Map());
        }
      }

      function recordEmitted(messages: RaftMessage[]) {
        for (const orig of messages) {
          const m = options.mutateEmittedMessage ? options.mutateEmittedMessage(orig) : orig;
          assert.equal(m.protocolVersion, RPC_PROTOCOL_VERSION);
          switch (m.type) {
            case "RequestVoteReq":
              emittedRVReqs.set(rvReqKey(m.term, m.from, m.to, m.lastLogIdx, m.lastLogTerm), m);
              stats.rpcEmitted.rvReqs += 1;
              break;
            case "RequestVoteResp":
              emittedRVResps.set(rvRespKey(m.term, m.from, m.to, m.granted), m);
              stats.rpcEmitted.rvResps += 1;
              break;
            case "AppendEntriesReq":
              emittedAEReqs.set(
                aeReqKey(m.term, m.from, m.to, m.prevLogIdx, m.prevLogTerm, m.entries, m.leaderCommit),
                m,
              );
              stats.rpcEmitted.aeReqs += 1;
              break;
            case "AppendEntriesResp":
              emittedAEResps.set(
                aeRespKey(m.term, m.from, m.to, m.success, m.matchIdx, m.conflictTerm, m.conflictIndex),
                m,
              );
              stats.rpcEmitted.aeResps += 1;
              break;
            case "InstallSnapshotReq": {
              const hist = parseSnapshotHistory(m.lastIncludedIndex, m.data);
              emittedSnapReqs.set(
                snapReqKey(m.term, m.from, m.to, m.lastIncludedIndex, m.lastIncludedTerm, hist, m.config),
                m,
              );
              stats.rpcEmitted.snapReqs += 1;
              break;
            }
            case "InstallSnapshotResp":
              emittedSnapResps.set(snapRespKey(m.term, m.from, m.to, m.success, m.matchIdx), m);
              stats.rpcEmitted.snapResps += 1;
              break;
            default:
              throw new Error(`Unexpected RPC type in integrated MBT: ${m.type}`);
          }
        }
      }

      function handleStage1Ready(id: string, ready: NodeReady, originatingAE?: AEReqMsg) {
        const n = nodes.get(id)!;
        assert.equal(ready.committedEntries.length, 0, "Stage 1 must not advance lastApplied");
        if (ready.persist) {
          assert.equal(n.gatePhase, "awaiting_persist");
          assert.equal(ready.messages.length, 0, "Path 2B must emit zero outbound messages before confirmPersist()");
          assert.equal(ready.installedSnapshot, undefined, "Path 2B must not expose installedSnapshot before confirmPersist()");
          pendingPersists.set(id, ready.persist);
          // NC-3 fault hook: simulate an unauthorized pre-persist AppendEntriesResp leak!
          if (options.leakPrePersistMessages && originatingAE) {
            recordEmitted([
              {
                protocolVersion: RPC_PROTOCOL_VERSION,
                type: "AppendEntriesResp",
                term: ready.persist.currentTerm,
                from: id,
                to: originatingAE.from,
                success: true,
                matchIdx: originatingAE.prevLogIdx + originatingAE.entries.length,
                conflictTerm: 0,
                conflictIndex: 1,
              },
            ]);
          }
        } else {
          assert.equal(n.gatePhase, "ready");
          stats.immediateReleases += 1;
          recordEmitted(ready.messages);
        }
      }

      function rebootFromDisk(id: string) {
        const diskState = disks.get(id)!.load();
        const freshNode = makeNode(id, diskState);
        nodes.set(id, freshNode);
        pendingPersists.set(id, null);
        pendingProps.get(id)!.clear();

        const sm = sms.get(id)!;
        if (!diskState || diskState.snapshotIndex === 0) {
          assert.equal(freshNode.applyStatus, "synced");
          assert.equal(freshNode.canReadLocalState(), true);
          if (!options.skipRestartReset) {
            if (typeof (sm as HistoryStateMachineWithReset).reset === "function") {
              (sm as HistoryStateMachineWithReset).reset();
            } else {
              sm.restore(initialSmSnapshots.get(id)!);
            }
          }
        } else {
          // snapshotIndex > 0: node starts in restore_pending and blocks local reads until restoreSnapshot!
          assert.equal(freshNode.applyStatus, "restore_pending");
          assert.equal(freshNode.canReadLocalState(), false);
          // Clear in-memory SM to mirror fresh process init before Stage 3A restoreSnapshot() runs
          if (typeof (sm as HistoryStateMachineWithReset).reset === "function") {
            (sm as HistoryStateMachineWithReset).reset();
          } else {
            sm.restore(initialSmSnapshots.get(id)!);
          }
        }
      }

      initAll();

      return {
        step(action: string, picks: Record<string, unknown>) {
          switch (action) {
            case "init":
              initAll();
              break;

            case "timeout": {
              const id = String(picks.id);
              const n = nodes.get(id)!;
              const ready = n.startElection();
              assert.ok(ready.persist, `timeout on ${id} must enter awaiting_persist`);
              handleStage1Ready(id, ready);
              break;
            }

            case "persistOk": {
              const id = String(picks.id);
              const n = nodes.get(id)!;
              const pend = pendingPersists.get(id);
              assert.ok(pend !== null && pend !== undefined, `persistOk on ${id} without pending persist`);
              assert.equal(n.gatePhase, "awaiting_persist");
              disks.get(id)!.write(pend);
              pendingPersists.set(id, null);
              const released = n.confirmPersist();
              assert.equal(n.gatePhase, "ready");
              stats.persistedReleases += 1;
              recordEmitted(released.messages);
              break;
            }

            case "persistFail": {
              const id = String(picks.id);
              const diskWroteNew = Boolean(picks.diskWroteNew);
              const n = nodes.get(id)!;
              const pend = pendingPersists.get(id);
              assert.ok(pend !== null && pend !== undefined, `persistFail on ${id} without pending persist`);
              assert.equal(n.gatePhase, "awaiting_persist");
              if (diskWroteNew) {
                disks.get(id)!.write(pend);
                stats.persistFailsNew += 1;
              } else {
                stats.persistFailsOld += 1;
              }
              pendingPersists.set(id, null);
              n.failPersist();
              assert.equal(n.gatePhase, "halted");
              assert.equal(n.canReadLocalState(), false);
              pendingProps.get(id)!.clear();
              break;
            }

            case "crashBeforeConfirm": {
              const id = String(picks.id);
              const diskWroteNew = Boolean(picks.diskWroteNew);
              const n = nodes.get(id)!;
              const pend = pendingPersists.get(id);
              assert.ok(pend !== null && pend !== undefined, `crashBeforeConfirm on ${id} without pending persist`);
              assert.equal(n.gatePhase, "awaiting_persist");
              if (diskWroteNew) {
                disks.get(id)!.write(pend);
              }
              stats.crashesBeforeConfirm += 1;
              rebootFromDisk(id);
              break;
            }

            case "crashAndRecover": {
              const id = String(picks.id);
              rebootFromDisk(id);
              break;
            }

            case "deliverRVReq": {
              const raw = picks.req as Record<string, unknown>;
              const key = rvReqKey(
                toNum(raw.term),
                String(raw.from),
                String(raw.to),
                toNum(raw.lastLogIdx),
                toNum(raw.lastLogTerm),
              );
              const msg = emittedRVReqs.get(key);
              assert.ok(msg, `deliverRVReq: RaftNode never emitted RequestVoteReq ${key}`);
              emittedRVReqs.delete(key);
              const ready = nodes.get(msg.to)!.stepMessage(msg);
              handleStage1Ready(msg.to, ready);
              break;
            }

            case "deliverRVResp": {
              const raw = picks.resp as Record<string, unknown>;
              const key = rvRespKey(
                toNum(raw.term),
                String(raw.from),
                String(raw.to),
                Boolean(raw.granted),
              );
              const msg = emittedRVResps.get(key);
              assert.ok(msg, `deliverRVResp: RaftNode never emitted RequestVoteResp ${key}`);
              emittedRVResps.delete(key);
              const ready = nodes.get(msg.to)!.stepMessage(msg);
              handleStage1Ready(msg.to, ready);
              break;
            }

            case "proposeCmd": {
              const leader = String(picks.leader);
              const cmd = String(picks.cmd);
              const n = nodes.get(leader)!;
              const res = n.propose(cmd);
              assert.equal(res.ok, true, `proposeCmd on ${leader} failed`);
              assert.ok(res.index !== undefined && res.term !== undefined);
              assert.ok(res.ready.persist);
              pendingProps.get(leader)!.set(res.index, { index: res.index, term: res.term, command: cmd });
              handleStage1Ready(leader, res.ready);
              break;
            }

            case "proposeConfig": {
              const leader = String(picks.leader);
              const n = nodes.get(leader)!;
              const res = n.proposeConfigChange(["s2", "s3", "s4"]);
              assert.equal(res.ok, true, `proposeConfig on ${leader} failed: ${res.reason}`);
              assert.ok(res.ready.persist);
              handleStage1Ready(leader, res.ready);
              break;
            }

            case "sendReplication": {
              const leader = String(picks.leader);
              const peer = String(picks.peer);
              const n = nodes.get(leader)!;
              const ready = n.replicateTo(peer);
              assert.equal(ready.persist, undefined, "sendReplication must be Path 2A");
              assert.equal(ready.messages.length, 1, `sendReplication(${leader}->${peer}) must emit 1 RPC`);
              handleStage1Ready(leader, ready);
              break;
            }

            case "deliverAEReq": {
              const raw = picks.req as Record<string, unknown>;
              const entries = (raw.entries as Record<string, unknown>[]).map(e => ({
                term: toNum(e.term),
                payload: decodePayload(e.payload as Record<string, unknown>),
              }));
              const key = aeReqKey(
                toNum(raw.term),
                String(raw.from),
                String(raw.to),
                toNum(raw.prevLogIdx),
                toNum(raw.prevLogTerm),
                entries,
                toNum(raw.leaderCommit),
              );
              const msg = emittedAEReqs.get(key);
              assert.ok(msg, `deliverAEReq: RaftNode never emitted AppendEntriesReq ${key}`);
              emittedAEReqs.delete(key);
              const ready = nodes.get(msg.to)!.stepMessage(msg);
              handleStage1Ready(msg.to, ready, msg);
              break;
            }

            case "deliverAEResp": {
              const raw = picks.resp as Record<string, unknown>;
              const key = aeRespKey(
                toNum(raw.term),
                String(raw.from),
                String(raw.to),
                Boolean(raw.success),
                toNum(raw.matchIdx),
                toNum(raw.conflictTerm),
                toNum(raw.conflictIndex),
              );
              const msg = emittedAEResps.get(key);
              assert.ok(msg, `deliverAEResp: RaftNode never emitted AppendEntriesResp ${key}`);
              emittedAEResps.delete(key);
              const ready = nodes.get(msg.to)!.stepMessage(msg);
              handleStage1Ready(msg.to, ready);
              break;
            }

            case "deliverSnapReq": {
              const raw = picks.req as Record<string, unknown>;
              const key = snapReqKey(
                toNum(raw.term),
                String(raw.from),
                String(raw.to),
                toNum(raw.lastIncludedIndex),
                toNum(raw.lastIncludedTerm),
                decodeHistory(raw.snapHistory),
                decodeConfig(raw.config as Record<string, unknown>),
              );
              const msg = emittedSnapReqs.get(key);
              assert.ok(msg, `deliverSnapReq: RaftNode never emitted InstallSnapshotReq ${key}`);
              emittedSnapReqs.delete(key);
              const ready = nodes.get(msg.to)!.stepMessage(msg);
              handleStage1Ready(msg.to, ready);
              break;
            }

            case "deliverSnapResp": {
              const raw = picks.resp as Record<string, unknown>;
              const key = snapRespKey(
                toNum(raw.term),
                String(raw.from),
                String(raw.to),
                Boolean(raw.success),
                toNum(raw.matchIdx),
              );
              const msg = emittedSnapResps.get(key);
              assert.ok(msg, `deliverSnapResp: RaftNode never emitted InstallSnapshotResp ${key}`);
              emittedSnapResps.delete(key);
              const ready = nodes.get(msg.to)!.stepMessage(msg);
              handleStage1Ready(msg.to, ready);
              break;
            }

            case "restoreSnapshot": {
              const id = String(picks.id);
              const n = nodes.get(id)!;
              const snap = n.pendingSnapshotRestore();
              assert.ok(snap !== null, `restoreSnapshot on ${id}: no pendingSnapshotRestore`);
              assert.equal(n.canReadLocalState(), false, "local reads must be blocked before snapshot restore");
              sms.get(id)!.restore(snap.data);
              assert.equal(n.confirmSnapshotRestored(snap.index), true);
              assert.equal(n.applyStatus, "synced");
              assert.equal(n.canReadLocalState(), true);
              for (const k of [...pendingProps.get(id)!.keys()]) {
                if (k <= snap.index) pendingProps.get(id)!.delete(k);
              }
              stats.snapshotRestores += 1;
              break;
            }

            case "applyNext": {
              const id = String(picks.id);
              const n = nodes.get(id)!;
              const next = n.nextEntryToApply();
              assert.ok(next !== null, `applyNext on ${id}: nextEntryToApply() returned null`);
              if (next.payload.tag === "command") {
                sms.get(id)!.apply(next.payload.command, next.index);
              }
              const prop = pendingProps.get(id)!.get(next.index);
              const canAck =
                prop !== undefined && n.canCompleteProposal(prop.index, prop.term, prop.command);
              assert.equal(n.confirmApplied(next.index), true);
              if (prop !== undefined) {
                pendingProps.get(id)!.delete(next.index);
                if (canAck) {
                  // Do NOT filter on `next.payload.tag === "command"` or substitute the
                  // applied entry's fields: record the pending proposal's own identity
                  // `(prop.index, prop.term, prop.command)` and assert exact agreement
                  // with the applied entry so erroneous completion fails loudly.
                  assert.equal(
                    next.payload.tag,
                    "command",
                    `canCompleteProposal succeeded on non-command entry '${next.payload.tag}' at index ${next.index}`,
                  );
                  assert.equal(
                    next.index,
                    prop.index,
                    `acknowledged proposal index ${prop.index} != applied index ${next.index}`,
                  );
                  assert.equal(
                    next.term,
                    prop.term,
                    `acknowledged proposal term ${prop.term} != applied term ${next.term}`,
                  );
                  assert.equal(
                    next.payload.command,
                    prop.command,
                    `acknowledged proposal command ${prop.command} != applied command ${next.payload.command}`,
                  );
                  const ackKey = `${prop.index}:${prop.term}:${prop.command}`;
                  ackedWrites.set(ackKey, {
                    index: prop.index,
                    term: prop.term,
                    command: prop.command,
                  });
                  stats.ackedWrites += 1;
                }
              }
              stats.appliedEntries += 1;
              break;
            }

            case "failApply": {
              const id = String(picks.id);
              const n = nodes.get(id)!;
              // Simulate dirty partial mutation before apply()/restore() throws
              sms.get(id)!.injectDirtyMutation();
              n.failApply();
              assert.equal(n.gatePhase, "halted");
              assert.equal(n.canReadLocalState(), false, "failApply() must block local reads of dirty SM");
              pendingProps.get(id)!.clear();
              stats.failApplies += 1;
              break;
            }

            case "compact": {
              const id = String(picks.id);
              const n = nodes.get(id)!;
              assert.equal(n.canReadLocalState(), true);
              const snapData = sms.get(id)!.snapshot();
              const compactTo = n.lastApplied;
              const res = n.compact(compactTo, snapData, compactTo);
              assert.equal(res.ok, true, `compact(${compactTo}) on ${id} failed`);
              assert.ok(res.ready.persist);
              handleStage1Ready(id, res.ready);
              break;
            }

            default:
              throw new Error(`Unknown integrated Quint action: ${action}`);
          }
        },

        getState() {
          const nodesOut = new Map<string, unknown>();
          for (const id of NODE_IDS) {
            const n = nodes.get(id)!;
            const d = n.durableState();
            const diskPersisted = disks.get(id)!.load();
            const diskDurable = diskPersisted
              ? {
                  currentTerm: diskPersisted.currentTerm,
                  votedFor: diskPersisted.votedFor,
                  snapshotIndex: diskPersisted.snapshotIndex,
                  snapshotTerm: diskPersisted.snapshotTerm,
                  snapshotData: diskPersisted.snapshotData,
                  snapshotConfig: diskPersisted.snapshotConfig,
                  log: diskPersisted.log.map(cloneEntry),
                }
              : {
                  currentTerm: 0,
                  votedFor: "",
                  snapshotIndex: 0,
                  snapshotTerm: 0,
                  snapshotData: "",
                  snapshotConfig: {
                    oldMembers: initialMembersFor(id),
                    newMembers: initialMembersFor(id),
                    inJoint: false,
                  },
                  log: [] as LogEntry[],
                };

            const durableSnapHist = parseSnapshotHistory(d.snapshotIndex, d.snapshotData);
            const diskSnapHist = parseSnapshotHistory(diskDurable.snapshotIndex, diskDurable.snapshotData);
            const sm = sms.get(id)!;

            // Only compare appliedHistory when node is not halted (halted node may hold hidden dirty SM state!)
            assert.equal(
              n.canReadLocalState(),
              n.gatePhase !== "halted" && n.applyStatus === "synced",
              `canReadLocalState mismatch on ${id}`,
            );

            nodesOut.set(id, {
              disk: projectDurable(diskDurable),
              diskSnapshotHistory: projectHistory(diskSnapHist),
              durable: projectDurable(d),
              durableSnapshotHistory: projectHistory(durableSnapHist),
              gatePhase: n.gatePhase,
              applyStatus: n.applyStatus,
              role: n.role,
              commitIndex: BigInt(n.commitIndex),
              lastApplied: BigInt(n.lastApplied),
              config: projectConfig(n.config),
              lastConfigIndex: BigInt(n.lastConfigIndex),
              votesGranted: n.role === "follower" ? new Set<string>() : new Set(n.votesGranted),
              nextIndex: n.role === "leader" ? mapNumToBigInt(n.nextIndex) : new Map<string, bigint>(),
              matchIndex: n.role === "leader" ? mapNumToBigInt(n.matchIndex) : new Map<string, bigint>(),
              appliedHistory:
                n.gatePhase !== "halted" && n.applyStatus === "synced"
                  ? projectHistory(sm.history)
                  : [],
            });
          }

          return {
            nodes: nodesOut,
            ackedClientWrites: new Set(
              [...ackedWrites.values()].map(a => ({
                index: BigInt(a.index),
                term: BigInt(a.term),
                command: a.command,
              })),
            ),
            rvReqs: new Set(
              [...emittedRVReqs.values()].map(r => ({
                term: BigInt(r.term),
                from: r.from,
                to: r.to,
                lastLogIdx: BigInt(r.lastLogIdx),
                lastLogTerm: BigInt(r.lastLogTerm),
              })),
            ),
            rvResps: new Set(
              [...emittedRVResps.values()].map(r => ({
                term: BigInt(r.term),
                from: r.from,
                to: r.to,
                granted: r.granted,
              })),
            ),
            aeReqs: new Set(
              [...emittedAEReqs.values()].map(r => ({
                term: BigInt(r.term),
                from: r.from,
                to: r.to,
                prevLogIdx: BigInt(r.prevLogIdx),
                prevLogTerm: BigInt(r.prevLogTerm),
                entries: r.entries.map(projectLogEntry),
                leaderCommit: BigInt(r.leaderCommit),
              })),
            ),
            aeResps: new Set(
              [...emittedAEResps.values()].map(r => ({
                term: BigInt(r.term),
                from: r.from,
                to: r.to,
                success: r.success,
                matchIdx: BigInt(r.matchIdx),
                conflictTerm: BigInt(r.conflictTerm),
                conflictIndex: BigInt(r.conflictIndex),
              })),
            ),
            snapReqs: new Set(
              [...emittedSnapReqs.values()].map(r => ({
                term: BigInt(r.term),
                from: r.from,
                to: r.to,
                lastIncludedIndex: BigInt(r.lastIncludedIndex),
                lastIncludedTerm: BigInt(r.lastIncludedTerm),
                snapHistory: projectHistory(parseSnapshotHistory(r.lastIncludedIndex, r.data)),
                config: projectConfig(r.config),
              })),
            ),
            snapResps: new Set(
              [...emittedSnapResps.values()].map(r => ({
                term: BigInt(r.term),
                from: r.from,
                to: r.to,
                success: r.success,
                matchIdx: BigInt(r.matchIdx),
              })),
            ),
          };
        },
      };
}

export async function runIntegratedMBT(options: IntegratedMBTOptions = {}): Promise<IntegratedMBTStats> {
  const { runQuintMBT } = await loadConnect();
  const nTraces = options.nTraces ?? 120;
  const maxSteps = options.maxSteps ?? 80;
  const seed = options.seed ?? "0x42";

  const stats: IntegratedMBTStats = {
    tracesReplayed: 0,
    totalSteps: 0,
    actionCounts: {},
    rpcEmitted: { rvReqs: 0, rvResps: 0, aeReqs: 0, aeResps: 0, snapReqs: 0, snapResps: 0 },
    persistedReleases: 0,
    immediateReleases: 0,
    persistFailsOld: 0,
    persistFailsNew: 0,
    crashesBeforeConfirm: 0,
    failApplies: 0,
    snapshotRestores: 0,
    appliedEntries: 0,
    ackedWrites: 0,
  };

  const report = await runQuintMBT({
    spec: "specs/raft_integrated.qnt",
    main: "raft_integrated",
    nTraces,
    maxSteps,
    seed,
    invariant: "IntegratedSafety",
    requiredActions: options.checkRequiredActions === false ? undefined : REQUIRED_INTEGRATED_ACTIONS,
    createDriver: () => createIntegratedDriver(options, stats),
    extractSpecState(decoded: Record<string, unknown>) {
      const rawNodes = getVar(decoded, "nodes") as Map<string, Record<string, unknown>>;
      const nodesOut = new Map<string, unknown>();
      for (const [id, n] of rawNodes.entries()) {
        const role = String(n.role);
        const gatePhase = String(n.gatePhase);
        const applyStatus = String(n.applyStatus);
        nodesOut.set(id, {
          disk: n.disk,
          diskSnapshotHistory: n.diskSnapshotHistory,
          durable: n.durable,
          durableSnapshotHistory: n.durableSnapshotHistory,
          gatePhase,
          applyStatus,
          role,
          commitIndex: n.commitIndex,
          lastApplied: n.lastApplied,
          config: n.config,
          lastConfigIndex: n.lastConfigIndex,
          votesGranted: role === "follower" ? new Set<string>() : n.votesGranted,
          nextIndex: role === "leader" ? n.nextIndex : new Map<string, bigint>(),
          matchIndex: role === "leader" ? n.matchIndex : new Map<string, bigint>(),
          appliedHistory: gatePhase !== "halted" && applyStatus === "synced" ? n.appliedHistory : [],
        });
      }
      return {
        nodes: nodesOut,
        ackedClientWrites: getVar(decoded, "ackedClientWrites"),
        rvReqs: getVar(decoded, "rvReqs"),
        rvResps: getVar(decoded, "rvResps"),
        aeReqs: getVar(decoded, "aeReqs"),
        aeResps: getVar(decoded, "aeResps"),
        snapReqs: getVar(decoded, "snapReqs"),
        snapResps: getVar(decoded, "snapResps"),
      };
    },
  });

  stats.tracesReplayed = report.tracesReplayed;
  stats.totalSteps = report.totalSteps;
  stats.actionCounts = report.actionCounts;
  return stats;
}
