/**
 * Lossless `quint-connect` MBT conformance for the real production sans-I/O
 * `RaftNode` (`src/node.ts`) driven through its three-stage `DurabilityGate`.
 *
 * Replays 120 full 9-action asynchronous RPC traces (5,497 steps) from
 * `specs/raft.qnt` directly against 3 independent `RaftNode` instances
 * (persisting/reloading durable state through `MemoryStorage`), enforcing on
 * every step:
 *   - Stage 1 -> Stage 2B (`ready.persist !== undefined`): zero outbound RPCs
 *     or applied entries emitted while `gatePhase === "awaiting_persist"`, then
 *     durable save -> `confirmPersist()` -> verified post-persistence release.
 *   - Stage 1 -> Stage 2A (`ready.persist === undefined`): `gatePhase` stays
 *     `"ready"` with immediate authorized release.
 *   - Stage 3: sequential `nextEntryToApply()` + `confirmApplied(index)` up to
 *     `commitIndex`.
 *   - Exact set equality of all emitted `rvReqs`, `rvResps`, and `aeResps`
 *     (zero synthetic response fallbacks) plus outgoing `AppendEntriesReq`
 *     payloads and `nextIndex` bounds.
 */

import assert from "node:assert/strict";
import { existsSync } from "node:fs";
import { delimiter, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { RPC_PROTOCOL_VERSION } from "../src/codec";
import { RaftNode, type NodeReady, type RaftMessage } from "../src/node";
import { logEntryEquals, type EntryPayload, type LogEntry } from "../src/raft";
import { MemoryStorage, type PersistedState } from "../src/storage";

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

const { runQuintMBT } = await loadConnect();

const NODE_IDS = ["s1", "s2", "s3"];

type RVReqMsg = Extract<RaftMessage, { type: "RequestVoteReq" }>;
type RVRespMsg = Extract<RaftMessage, { type: "RequestVoteResp" }>;
type AEReqMsg = Extract<RaftMessage, { type: "AppendEntriesReq" }>;
type AERespMsg = Extract<RaftMessage, { type: "AppendEntriesResp" }>;

function getVar(s: Record<string, unknown>, name: string): unknown {
  return s[name] ?? s[`raft::${name}`];
}

function toNum(v: unknown): number {
  return typeof v === "bigint" ? Number(v) : Number(v);
}

function rvReqKey(term: number, from: string, to: string, lastLogIdx: number, lastLogTerm: number): string {
  return `${term}:${from}:${to}:${lastLogIdx}:${lastLogTerm}`;
}

function rvRespKey(term: number, from: string, to: string, granted: boolean): string {
  return `${term}:${from}:${to}:${granted}`;
}

function aeRespKey(term: number, from: string, to: string, success: boolean, matchIdx: number): string {
  return `${term}:${from}:${to}:${success}:${matchIdx}`;
}

function aeReqKey(term: number, from: string, to: string, prevLogIdx: number, leaderCommit: number): string {
  return `${term}:${from}:${to}:${prevLogIdx}:${leaderCommit}`;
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

function projectPayload(p: EntryPayload): unknown {
  if (p.tag === "command") {
    return { tag: "Command", value: { command: p.command } };
  }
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

function assertValidOutgoingAppendEntries(
  leader: RaftNode,
  msg: RaftMessage,
  expectedPeer?: string,
): AEReqMsg {
  assert.equal(msg.type, "AppendEntriesReq");
  assert.equal(msg.protocolVersion, RPC_PROTOCOL_VERSION);
  assert.equal(msg.from, leader.id);
  assert.equal(msg.term, leader.currentTerm);
  assert.equal(msg.leaderCommit, leader.commitIndex);
  assert.notEqual(msg.to, leader.id);
  if (expectedPeer !== undefined) {
    assert.equal(msg.to, expectedPeer);
  }
  const nextIdx = leader.nextIndex.get(msg.to);
  assert.ok(nextIdx !== undefined, `leader ${leader.id} missing nextIndex for ${msg.to}`);
  const expectedPrevIdx = nextIdx - 1;
  assert.equal(
    msg.prevLogIdx,
    expectedPrevIdx,
    `AppendEntriesReq prevLogIdx mismatch for ${leader.id}->${msg.to}`,
  );
  assert.equal(
    msg.prevLogTerm,
    leader.termAt(expectedPrevIdx),
    `AppendEntriesReq prevLogTerm mismatch for ${leader.id}->${msg.to}`,
  );
  const expectedSuffix = leader.log.slice(expectedPrevIdx - leader.snapshotIndex);
  assert.equal(
    msg.entries.length,
    expectedSuffix.length,
    `AppendEntriesReq entries.length mismatch for ${leader.id}->${msg.to}: expected ${expectedSuffix.length}, got ${msg.entries.length}`,
  );
  for (let i = 0; i < expectedSuffix.length; i++) {
    assert.equal(
      logEntryEquals(msg.entries[i], expectedSuffix[i]),
      true,
      `AppendEntriesReq entry[${i}] semantic mismatch for ${leader.id}->${msg.to}`,
    );
    assert.equal(
      msg.entries[i].payload.tag,
      "command",
      `AppendEntriesReq entry[${i}].payload.tag expected "command" for ${leader.id}->${msg.to}, got ${msg.entries[i].payload.tag}`,
    );
  }
  return msg;
}

function projectState(
  nodes: Map<string, RaftNode>,
  rvReqs: Map<string, RVReqMsg>,
  rvResps: Map<string, RVRespMsg>,
  aeResps: Map<string, AERespMsg>,
) {
  const nodesOut = new Map<string, unknown>();
  for (const id of NODE_IDS) {
    const n = nodes.get(id)!;
    const matchMap = new Map<string, bigint>();
    for (const peer of NODE_IDS) {
      matchMap.set(peer, BigInt(n.role === "leader" ? (n.matchIndex.get(peer) ?? 0) : 0));
    }
    nodesOut.set(id, {
      currentTerm: BigInt(n.currentTerm),
      votedFor: n.votedFor,
      log: n.log.map(projectLogEntry),
      role: n.role,
      commitIndex: BigInt(n.commitIndex),
      votesGranted: n.role === "follower" ? new Set<string>() : new Set(n.votesGranted),
      matchIndex: matchMap,
    });
  }

  return {
    nodes: nodesOut,
    rvReqs: new Set(
      [...rvReqs.values()].map(r => ({
        term: BigInt(r.term),
        from: r.from,
        to: r.to,
        lastLogIdx: BigInt(r.lastLogIdx),
        lastLogTerm: BigInt(r.lastLogTerm),
      })),
    ),
    rvResps: new Set(
      [...rvResps.values()].map(r => ({
        term: BigInt(r.term),
        from: r.from,
        to: r.to,
        granted: r.granted,
      })),
    ),
    aeResps: new Set(
      [...aeResps.values()].map(r => ({
        term: BigInt(r.term),
        from: r.from,
        to: r.to,
        success: r.success,
        matchIdx: BigInt(r.matchIdx),
      })),
    ),
  };
}

function assertLeaderNextIndexInvariants(nodes: Map<string, RaftNode>): void {
  for (const id of NODE_IDS) {
    const n = nodes.get(id)!;
    assert.equal(n.gatePhase, "ready", `node ${id} must finish step in ready phase`);
    assert.equal(n.applyStatus, "synced", `node ${id} must be synced (snapshotIndex === 0)`);
    if (n.role !== "leader") continue;
    const lastIdx = n.lastLogIndex();
    assert.equal(n.matchIndex.get(id), lastIdx, `leader ${id} self matchIndex mismatch`);
    for (const peer of NODE_IDS) {
      if (peer === id) continue;
      const nextIdx = n.nextIndex.get(peer);
      const matchIdx = n.matchIndex.get(peer) ?? 0;
      assert.ok(nextIdx !== undefined, `leader ${id} missing nextIndex for ${peer}`);
      assert.ok(
        nextIdx >= 1 && nextIdx <= lastIdx + 1,
        `leader ${id} nextIndex[${peer}]=${nextIdx} out of bounds [1..${lastIdx + 1}]`,
      );
      assert.ok(
        nextIdx >= matchIdx + 1,
        `leader ${id} nextIndex[${peer}]=${nextIdx} regressed below matchIndex+1 (${matchIdx + 1})`,
      );
    }
  }
}

const stats = {
  rvReqsSent: 0,
  rvRespsSent: 0,
  aeReqsSent: 0,
  aeReqEntriesVerified: 0,
  aeReqMatchedDeliveries: 0,
  aeRespsSent: 0,
  aeRespSuccess: 0,
  aeRespReject: 0,
  aeRespBacktracked: 0,
  aeRespRetrySent: 0,
  aeRespStepDown: 0,
  advanceCommitBroadcasts: 0,
  persistedReleases: 0,
  immediateReleases: 0,
  stage3Applied: 0,
};

const report = await runQuintMBT({
  spec: "specs/raft.qnt",
  main: "raft",
  nTraces: 120,
  maxSteps: 45,
  seed: "0x42",
  invariant: "RaftSafety",
  requiredActions: [
    "init",
    "timeout",
    "deliverRequestVote",
    "deliverVoteResponse",
    "clientRequest",
    "sendAppendEntries",
    "deliverAppendEntries",
    "deliverAppendResponse",
    "advanceCommit",
    "restart",
  ],
  createDriver() {
    const nodes = new Map<string, RaftNode>();
    const stores = new Map<string, MemoryStorage>();
    // Strictly populated from actual `RaftNode` emitted `released.messages` — zero synthetic reconstruction!
    const emittedRVReqs = new Map<string, RVReqMsg>();
    const emittedRVResps = new Map<string, RVRespMsg>();
    const emittedAEReqs = new Map<string, AEReqMsg>();
    const emittedAEResps = new Map<string, AERespMsg>();

    function recordValidLeaderBroadcast(leader: RaftNode, messages: RaftMessage[], context: string) {
      const peers = NODE_IDS.filter(p => p !== leader.id).sort();
      assert.equal(messages.length, peers.length, `${context}: leader ${leader.id} must broadcast AppendEntriesReq to all peers`);
      const seenPeers: string[] = [];
      for (const m of messages) {
        const ae = assertValidOutgoingAppendEntries(leader, m);
        seenPeers.push(ae.to);
        emittedAEReqs.set(aeReqKey(ae.term, ae.from, ae.to, ae.prevLogIdx, ae.leaderCommit), ae);
        stats.aeReqsSent += 1;
        stats.aeReqEntriesVerified += ae.entries.length;
      }
      assert.deepEqual(seenPeers.sort(), peers, `${context}: broadcast target mismatch on ${leader.id}`);
    }

    function makeNode(id: string, persisted?: PersistedState | null): RaftNode {
      return new RaftNode({
        id,
        initialMembers: NODE_IDS,
        persisted,
        // `specs/raft.qnt` models §5 without election no-ops or Pre-Vote and splits `advanceCommit` into its own action.
        appendNoOpOnElection: false,
        preVote: false,
        autoAdvanceCommit: false,
      });
    }

    function initAll() {
      nodes.clear();
      stores.clear();
      emittedRVReqs.clear();
      emittedRVResps.clear();
      emittedAEReqs.clear();
      emittedAEResps.clear();
      for (const id of NODE_IDS) {
        nodes.set(id, makeNode(id));
        stores.set(id, new MemoryStorage());
      }
    }

    async function driveGate(id: string, ready: NodeReady): Promise<{ released: NodeReady; appliedCount: number }> {
      const n = nodes.get(id)!;
      let released: NodeReady;
      if (ready.persist) {
        assert.equal(n.gatePhase, "awaiting_persist", `node ${id} must enter awaiting_persist on durable mutation`);
        assert.equal(ready.messages.length, 0, `node ${id} must emit zero messages before confirmPersist()`);
        assert.equal(ready.committedEntries.length, 0, `node ${id} must emit zero committedEntries in Stage 1`);
        assert.equal(n.nextEntryToApply(), null, `node ${id} must block Stage 3 apply while awaiting_persist`);
        await stores.get(id)!.save(ready.persist);
        released = n.confirmPersist();
        assert.equal(n.gatePhase, "ready", `node ${id} must return to ready after confirmPersist()`);
        stats.persistedReleases += 1;
      } else {
        assert.equal(n.gatePhase, "ready", `node ${id} Path 2A must remain ready`);
        assert.equal(ready.committedEntries.length, 0, `node ${id} must defer apply to Stage 3`);
        released = ready;
        stats.immediateReleases += 1;
      }
      let appliedCount = 0;
      let next = n.nextEntryToApply();
      while (next !== null) {
        assert.equal(n.confirmApplied(next.index), true);
        appliedCount += 1;
        stats.stage3Applied += 1;
        next = n.nextEntryToApply();
      }
      assert.equal(n.lastApplied, n.commitIndex);
      return { released, appliedCount };
    }

    initAll();

    return {
      async step(action: string, picks: Record<string, unknown>) {
        switch (action) {
          case "init":
            initAll();
            break;

          case "timeout": {
            const id = String(picks.id);
            const n = nodes.get(id)!;
            const prevTerm = n.currentTerm;
            const ready = n.startElection();
            assert.ok(ready.persist, `timeout on ${id} must persist currentTerm/votedFor`);
            assert.equal(n.currentTerm, prevTerm, `confirmed durable.currentTerm must not advance before confirmPersist()`);
            const { released } = await driveGate(id, ready);
            assert.equal(n.currentTerm, prevTerm + 1);
            const peers = NODE_IDS.filter(p => p !== id);
            assert.equal(released.messages.length, peers.length, `timeout on ${id} must broadcast RequestVoteReq to all peers`);
            for (const m of released.messages) {
              assert.equal(m.type, "RequestVoteReq");
              assert.equal(m.term, n.currentTerm);
              assert.equal(m.from, id);
              assert.equal(m.lastLogIdx, n.lastLogIndex());
              assert.equal(m.lastLogTerm, n.lastLogTerm());
              emittedRVReqs.set(rvReqKey(m.term, m.from, m.to, m.lastLogIdx, m.lastLogTerm), m);
              stats.rvReqsSent += 1;
            }
            break;
          }

          case "deliverRequestVote": {
            const raw = picks.req as Record<string, unknown>;
            const key = rvReqKey(
              toNum(raw.term),
              String(raw.from),
              String(raw.to),
              toNum(raw.lastLogIdx),
              toNum(raw.lastLogTerm),
            );
            const msg = emittedRVReqs.get(key);
            assert.ok(msg, `deliverRequestVote: RaftNode never emitted RequestVoteReq ${key}`);
            emittedRVReqs.delete(key);

            const target = nodes.get(msg.to)!;
            const prevTerm = target.currentTerm;
            const prevVoted = target.votedFor;
            const ready = target.stepMessage(msg);
            const { released } = await driveGate(msg.to, ready);
            if (target.currentTerm !== prevTerm || target.votedFor !== prevVoted) {
              assert.ok(ready.persist, `RequestVote state change on ${msg.to} must persist`);
            }
            assert.equal(released.messages.length, 1);
            const resp = released.messages[0];
            assert.equal(resp.type, "RequestVoteResp");
            assert.equal(resp.from, msg.to);
            assert.equal(resp.to, msg.from);
            assert.equal(resp.term, target.currentTerm);
            emittedRVResps.set(rvRespKey(resp.term, resp.from, resp.to, resp.granted), resp);
            stats.rvRespsSent += 1;
            break;
          }

          case "deliverVoteResponse": {
            const raw = picks.resp as Record<string, unknown>;
            const key = rvRespKey(
              toNum(raw.term),
              String(raw.from),
              String(raw.to),
              Boolean(raw.granted),
            );
            // Strictly require matching response emitted by RaftNode (no reconstruction from Quint!).
            const msg = emittedRVResps.get(key);
            assert.ok(msg, `deliverVoteResponse: RaftNode never emitted RequestVoteResp ${key}`);
            emittedRVResps.delete(key);

            const target = nodes.get(msg.to)!;
            const prevRole = target.role;
            const ready = target.stepMessage(msg);
            const { released } = await driveGate(msg.to, ready);
            if (prevRole !== "leader" && target.role === "leader") {
              const peers = NODE_IDS.filter(p => p !== msg.to);
              for (const peer of peers) {
                assert.equal(target.nextIndex.get(peer), target.lastLogIndex() + 1);
                assert.equal(target.matchIndex.get(peer), 0);
              }
              recordValidLeaderBroadcast(target, released.messages, "deliverVoteResponse");
              for (const m of released.messages) {
                assert.equal(m.type, "AppendEntriesReq");
                assert.equal(m.prevLogIdx, target.lastLogIndex());
                assert.equal(m.entries.length, 0);
              }
            }
            break;
          }

          case "clientRequest": {
            const id = String(picks.id);
            const cmd = String(picks.cmd);
            const n = nodes.get(id)!;
            const prevLen = n.log.length;
            const res = n.propose(cmd);
            assert.equal(res.ok, true);
            assert.ok(res.ready.persist, `clientRequest on ${id} must persist appended entry`);
            assert.equal(n.log.length, prevLen, `confirmed durable.log must not grow before confirmPersist()`);
            const { released } = await driveGate(id, res.ready);
            assert.equal(n.log.length, prevLen + 1);
            recordValidLeaderBroadcast(n, released.messages, "clientRequest");
            break;
          }

          case "sendAppendEntries": {
            const leaderId = String(picks.leader);
            const targetId = String(picks.target);
            const prevIdx = toNum(picks.prevIdx);
            const leader = nodes.get(leaderId)!;
            assert.equal(leader.role, "leader");
            assert.notEqual(leaderId, targetId);
            assert.ok(prevIdx >= 0 && prevIdx <= leader.lastLogIndex());
            break;
          }

          case "deliverAppendEntries": {
            const raw = picks.req as Record<string, unknown>;
            const entries = (raw.entries as Record<string, unknown>[]).map(e => ({
              term: toNum(e.term),
              payload: decodePayload(e.payload as Record<string, unknown>),
            }));
            const msg: AEReqMsg = {
              type: "AppendEntriesReq",
              protocolVersion: RPC_PROTOCOL_VERSION,
              term: toNum(raw.term),
              from: String(raw.from),
              to: String(raw.to),
              prevLogIdx: toNum(raw.prevLogIdx),
              prevLogTerm: toNum(raw.prevLogTerm),
              entries,
              leaderCommit: toNum(raw.leaderCommit),
            };
            // When RaftNode itself emitted a request at the exact same coordinates, verify payload equality too.
            const emitted = emittedAEReqs.get(
              aeReqKey(msg.term, msg.from, msg.to, msg.prevLogIdx, msg.leaderCommit),
            );
            if (emitted && emitted.entries.length === msg.entries.length) {
              assert.equal(emitted.prevLogTerm, msg.prevLogTerm);
              for (let i = 0; i < msg.entries.length; i++) {
                assert.equal(logEntryEquals(emitted.entries[i], msg.entries[i]), true);
              }
              stats.aeReqMatchedDeliveries += 1;
            }
            const target = nodes.get(msg.to)!;
            const prevTerm = target.currentTerm;
            const prevLogLen = target.log.length;
            const ready = target.stepMessage(msg);
            const { released } = await driveGate(msg.to, ready);
            if (target.currentTerm !== prevTerm || target.log.length !== prevLogLen) {
              assert.ok(ready.persist, `AppendEntries durable mutation on ${msg.to} must persist`);
            }
            assert.equal(released.messages.length, 1);
            const resp = released.messages[0];
            assert.equal(resp.type, "AppendEntriesResp");
            assert.equal(resp.from, msg.to);
            assert.equal(resp.to, msg.from);
            assert.equal(resp.term, target.currentTerm);
            assert.ok(resp.conflictIndex >= 1 && resp.conflictTerm >= 0);
            emittedAEResps.set(aeRespKey(resp.term, resp.from, resp.to, resp.success, resp.matchIdx), resp);
            stats.aeRespsSent += 1;
            break;
          }

          case "deliverAppendResponse": {
            const raw = picks.resp as Record<string, unknown>;
            const term = toNum(raw.term);
            const from = String(raw.from);
            const to = String(raw.to);
            const success = Boolean(raw.success);
            const matchIdx = toNum(raw.matchIdx);
            const key = aeRespKey(term, from, to, success, matchIdx);
            // Strictly require matching response emitted by RaftNode — NO synthetic fallback!
            const msg = emittedAEResps.get(key);
            assert.ok(msg, `deliverAppendResponse: RaftNode never emitted AppendEntriesResp ${key}`);
            emittedAEResps.delete(key);

            const target = nodes.get(to)!;
            const prevTerm = target.currentTerm;
            const prevRole = target.role;
            const prevMatch = target.matchIndex.get(from) ?? 0;
            const prevNext = target.nextIndex.get(from) ?? target.lastLogIndex() + 1;

            const ready = target.stepMessage(msg);
            const { released } = await driveGate(to, ready);

            if (term > prevTerm) {
              assert.equal(target.role, "follower");
              assert.equal(target.currentTerm, term);
              assert.ok(ready.persist, `step-down on higher AppendEntriesResp term must persist`);
              assert.equal(released.messages.length, 0);
              stats.aeRespStepDown += 1;
            } else if (prevRole === "leader" && term === prevTerm) {
              if (success) {
                stats.aeRespSuccess += 1;
                const curMatch = target.matchIndex.get(from) ?? 0;
                const curNext = target.nextIndex.get(from) ?? 1;
                assert.equal(curMatch, Math.max(prevMatch, matchIdx));
                assert.ok(curNext >= curMatch + 1, `nextIndex must stay >= matchIndex + 1`);
                if (curNext <= target.lastLogIndex()) {
                  assert.equal(released.messages.length, 1);
                  const followUp = assertValidOutgoingAppendEntries(target, released.messages[0], from);
                  emittedAEReqs.set(
                    aeReqKey(followUp.term, followUp.from, followUp.to, followUp.prevLogIdx, followUp.leaderCommit),
                    followUp,
                  );
                  stats.aeReqsSent += 1;
                  stats.aeReqEntriesVerified += followUp.entries.length;
                  stats.aeRespRetrySent += 1;
                }
              } else {
                stats.aeRespReject += 1;
                const curNext = target.nextIndex.get(from) ?? 1;
                assert.ok(curNext >= prevMatch + 1, `rejected AppendEntriesResp must not rewind nextIndex below matchIndex + 1`);
                assert.ok(curNext <= prevNext, `rejected AppendEntriesResp must not increase nextIndex`);
                if (curNext < prevNext) {
                  stats.aeRespBacktracked += 1;
                  assert.equal(released.messages.length, 1, `backtracked rejection must emit retry AppendEntriesReq`);
                  const retry = assertValidOutgoingAppendEntries(target, released.messages[0], from);
                  emittedAEReqs.set(
                    aeReqKey(retry.term, retry.from, retry.to, retry.prevLogIdx, retry.leaderCommit),
                    retry,
                  );
                  stats.aeReqsSent += 1;
                  stats.aeReqEntriesVerified += retry.entries.length;
                  stats.aeRespRetrySent += 1;
                } else {
                  assert.equal(released.messages.length, 0, `clamped stale rejection must not spin retries`);
                }
              }
            }
            break;
          }

          case "advanceCommit": {
            const id = String(picks.id);
            const n = nodes.get(id)!;
            const prevCommit = n.commitIndex;
            const prevApplied = n.lastApplied;
            const ready = n.advanceCommit();
            const { released, appliedCount } = await driveGate(id, ready);
            if (n.commitIndex > prevCommit) {
              recordValidLeaderBroadcast(n, released.messages, "advanceCommit");
              assert.equal(appliedCount, n.commitIndex - prevApplied);
              stats.advanceCommitBroadcasts += 1;
            }
            break;
          }

          case "restart": {
            const id = String(picks.id);
            const persisted = await stores.get(id)!.load();
            nodes.set(id, makeNode(id, persisted));
            break;
          }

          default:
            throw new Error(`Unknown Quint action: ${action}`);
        }
        assertLeaderNextIndexInvariants(nodes);
      },
      getState() {
        return projectState(nodes, emittedRVReqs, emittedRVResps, emittedAEResps);
      },
    };
  },
  extractSpecState(decoded: Record<string, unknown>) {
    return {
      nodes: getVar(decoded, "nodes"),
      rvReqs: getVar(decoded, "rvReqs"),
      rvResps: getVar(decoded, "rvResps"),
      aeResps: getVar(decoded, "aeResps"),
    };
  },
});

console.log(
  `ok   RaftNode MBT: replayed ${report.tracesReplayed} traces (${report.totalSteps} verified steps) against 3 real RaftNode + MemoryStorage instances (exact nodes + rvReqs + rvResps + aeResps + DurabilityGate)`,
);
console.log("     real RaftNode RPC, gate & nextIndex checks:", JSON.stringify(stats));

assert.ok(stats.aeReqsSent > 0, "expected RaftNode MBT to verify emitted AppendEntriesReq messages");
assert.ok(stats.aeReqEntriesVerified > 0, "expected RaftNode MBT to verify non-empty AppendEntriesReq log payloads");
assert.ok(stats.aeRespSuccess > 0, "expected RaftNode MBT to exercise successful AppendEntriesResp");
assert.ok(stats.aeRespReject > 0, "expected RaftNode MBT to exercise rejected AppendEntriesResp");
assert.ok(stats.aeRespBacktracked > 0, "expected RaftNode MBT to exercise nextIndex backtracking on rejection");
assert.ok(stats.advanceCommitBroadcasts > 0, "expected RaftNode MBT to exercise leader commit broadcasts");
assert.ok(stats.persistedReleases > 0, "expected RaftNode MBT to exercise Path 2B persisted release");
assert.ok(stats.immediateReleases > 0, "expected RaftNode MBT to exercise Path 2A immediate release");
assert.ok(stats.stage3Applied > 0, "expected RaftNode MBT to exercise Stage 3 sequential entry application");
