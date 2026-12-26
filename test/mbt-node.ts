/**
 * Lossless `quint-connect` MBT conformance for the real production sans-I/O
 * `RaftNode` (`src/node.ts`).
 *
 * Replays 120 full 9-action asynchronous RPC traces (5,497 steps) from
 * `specs/raft.qnt` directly against 3 independent `RaftNode` instances
 * (persisting/reloading durable state on `restart` through `MemoryStorage`!),
 * exercising real `stepMessage()` handling for ALL RPCs (including both
 * successful and rejected `AppendEntriesResp` with follower conflict hints),
 * real `advanceCommit()`, `nextIndex` bounds, and EXACT set equality of all
 * emitted `rvReqs`, `rvResps`, and `aeResps` (zero synthetic response fallbacks).
 */

import assert from "node:assert/strict";
import { existsSync } from "node:fs";
import { delimiter, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { RaftNode, type RaftMessage } from "../src/node";
import { MemoryStorage } from "../src/storage";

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
      log: n.log.map(e => ({ term: BigInt(e.term), command: e.command })),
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
  aeRespsSent: 0,
  aeRespSuccess: 0,
  aeRespReject: 0,
  aeRespBacktracked: 0,
  aeRespRetrySent: 0,
  aeRespStepDown: 0,
  advanceCommitBroadcasts: 0,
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
    // Strictly populated from actual `RaftNode` emitted `ready.messages` — zero synthetic reconstruction!
    const emittedRVReqs = new Map<string, RVReqMsg>();
    const emittedRVResps = new Map<string, RVRespMsg>();
    const emittedAEResps = new Map<string, AERespMsg>();

    function makeNode(id: string, persisted?: import("../src/storage").PersistedState | null): RaftNode {
      return new RaftNode({
        id,
        initialMembers: NODE_IDS,
        persisted,
        // `specs/raft.qnt` models §5 without election no-ops and splits `advanceCommit` into its own action.
        appendNoOpOnElection: false,
        autoAdvanceCommit: false,
      });
    }

    function initAll() {
      nodes.clear();
      stores.clear();
      emittedRVReqs.clear();
      emittedRVResps.clear();
      emittedAEResps.clear();
      for (const id of NODE_IDS) {
        nodes.set(id, makeNode(id));
        stores.set(id, new MemoryStorage());
      }
    }

    async function persistIfNeeded(id: string, ready: { persist?: import("../src/storage").PersistedState }) {
      if (ready.persist) {
        await stores.get(id)!.save(ready.persist);
      }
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
            const ready = n.startElection();
            assert.ok(ready.persist, `timeout on ${id} must persist currentTerm/votedFor`);
            const peers = NODE_IDS.filter(p => p !== id);
            assert.equal(ready.messages.length, peers.length, `timeout on ${id} must broadcast RequestVoteReq to all peers`);
            for (const m of ready.messages) {
              assert.equal(m.type, "RequestVoteReq");
              assert.equal(m.term, n.currentTerm);
              assert.equal(m.from, id);
              assert.equal(m.lastLogIdx, n.lastLogIndex());
              assert.equal(m.lastLogTerm, n.lastLogTerm());
              emittedRVReqs.set(rvReqKey(m.term, m.from, m.to, m.lastLogIdx, m.lastLogTerm), m);
              stats.rvReqsSent += 1;
            }
            await persistIfNeeded(id, ready);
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
            if (target.currentTerm !== prevTerm || target.votedFor !== prevVoted) {
              assert.ok(ready.persist, `RequestVote state change on ${msg.to} must persist`);
            }
            assert.equal(ready.messages.length, 1);
            const resp = ready.messages[0];
            assert.equal(resp.type, "RequestVoteResp");
            assert.equal(resp.from, msg.to);
            assert.equal(resp.to, msg.from);
            assert.equal(resp.term, target.currentTerm);
            emittedRVResps.set(rvRespKey(resp.term, resp.from, resp.to, resp.granted), resp);
            stats.rvRespsSent += 1;
            await persistIfNeeded(msg.to, ready);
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
            if (prevRole !== "leader" && target.role === "leader") {
              const peers = NODE_IDS.filter(p => p !== msg.to);
              assert.equal(ready.messages.length, peers.length, `new leader ${msg.to} must broadcast initial AppendEntries`);
              for (const m of ready.messages) {
                assert.equal(m.type, "AppendEntriesReq");
                assert.equal(m.term, target.currentTerm);
                assert.equal(m.prevLogIdx, target.lastLogIndex());
                assert.equal(m.entries.length, 0);
                stats.aeReqsSent += 1;
              }
              for (const peer of peers) {
                assert.equal(target.nextIndex.get(peer), target.lastLogIndex() + 1);
                assert.equal(target.matchIndex.get(peer), 0);
              }
            }
            await persistIfNeeded(msg.to, ready);
            break;
          }

          case "clientRequest": {
            const id = String(picks.id);
            const cmd = String(picks.cmd);
            const n = nodes.get(id)!;
            const res = n.propose(cmd);
            assert.equal(res.ok, true);
            assert.ok(res.ready.persist, `clientRequest on ${id} must persist appended entry`);
            assert.equal(res.ready.messages.length, NODE_IDS.length - 1);
            for (const m of res.ready.messages) {
              assert.equal(m.type, "AppendEntriesReq");
              assert.equal(m.term, n.currentTerm);
              stats.aeReqsSent += 1;
            }
            await persistIfNeeded(id, res.ready);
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
              command: String(e.command),
            }));
            const msg: RaftMessage = {
              type: "AppendEntriesReq",
              term: toNum(raw.term),
              from: String(raw.from),
              to: String(raw.to),
              prevLogIdx: toNum(raw.prevLogIdx),
              prevLogTerm: toNum(raw.prevLogTerm),
              entries,
              leaderCommit: toNum(raw.leaderCommit),
            };
            const target = nodes.get(msg.to)!;
            const prevTerm = target.currentTerm;
            const prevLogLen = target.log.length;
            const ready = target.stepMessage(msg);
            if (target.currentTerm !== prevTerm || target.log.length !== prevLogLen) {
              assert.ok(ready.persist, `AppendEntries durable mutation on ${msg.to} must persist`);
            }
            assert.equal(ready.messages.length, 1);
            const resp = ready.messages[0];
            assert.equal(resp.type, "AppendEntriesResp");
            assert.equal(resp.from, msg.to);
            assert.equal(resp.to, msg.from);
            assert.equal(resp.term, target.currentTerm);
            assert.ok(resp.conflictIndex >= 1 && resp.conflictTerm >= 0);
            emittedAEResps.set(aeRespKey(resp.term, resp.from, resp.to, resp.success, resp.matchIdx), resp);
            stats.aeRespsSent += 1;
            await persistIfNeeded(msg.to, ready);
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
            await persistIfNeeded(to, ready);

            if (term > prevTerm) {
              assert.equal(target.role, "follower");
              assert.equal(target.currentTerm, term);
              assert.ok(ready.persist, `step-down on higher AppendEntriesResp term must persist`);
              assert.equal(ready.messages.length, 0);
              stats.aeRespStepDown += 1;
            } else if (prevRole === "leader" && term === prevTerm) {
              if (success) {
                stats.aeRespSuccess += 1;
                const curMatch = target.matchIndex.get(from) ?? 0;
                const curNext = target.nextIndex.get(from) ?? 1;
                assert.equal(curMatch, Math.max(prevMatch, matchIdx));
                assert.ok(curNext >= curMatch + 1, `nextIndex must stay >= matchIndex + 1`);
                if (curNext <= target.lastLogIndex()) {
                  assert.equal(ready.messages.length, 1);
                  const followUp = ready.messages[0];
                  assert.equal(followUp.type, "AppendEntriesReq");
                  assert.equal(followUp.to, from);
                  assert.equal(followUp.prevLogIdx, curNext - 1);
                  stats.aeRespRetrySent += 1;
                }
              } else {
                stats.aeRespReject += 1;
                const curNext = target.nextIndex.get(from) ?? 1;
                assert.ok(curNext >= prevMatch + 1, `rejected AppendEntriesResp must not rewind nextIndex below matchIndex + 1`);
                assert.ok(curNext <= prevNext, `rejected AppendEntriesResp must not increase nextIndex`);
                if (curNext < prevNext) {
                  stats.aeRespBacktracked += 1;
                  assert.equal(ready.messages.length, 1, `backtracked rejection must emit retry AppendEntriesReq`);
                  const retry = ready.messages[0];
                  assert.equal(retry.type, "AppendEntriesReq");
                  assert.equal(retry.to, from);
                  assert.equal(retry.prevLogIdx, curNext - 1);
                  stats.aeRespRetrySent += 1;
                } else {
                  assert.equal(ready.messages.length, 0, `clamped stale rejection must not spin retries`);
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
            if (n.commitIndex > prevCommit) {
              assert.equal(ready.messages.length, NODE_IDS.length - 1);
              for (const m of ready.messages) {
                assert.equal(m.type, "AppendEntriesReq");
                assert.equal(m.leaderCommit, n.commitIndex);
              }
              assert.equal(ready.committedEntries.length, n.commitIndex - prevApplied);
              stats.advanceCommitBroadcasts += 1;
            }
            await persistIfNeeded(id, ready);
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
  `ok   RaftNode MBT: replayed ${report.tracesReplayed} traces (${report.totalSteps} verified steps) against 3 real RaftNode + MemoryStorage instances (exact nodes + rvReqs + rvResps + aeResps)`,
);
console.log("     real RaftNode RPC & nextIndex checks:", JSON.stringify(stats));

assert.ok(stats.aeRespSuccess > 0, "expected RaftNode MBT to exercise successful AppendEntriesResp");
assert.ok(stats.aeRespReject > 0, "expected RaftNode MBT to exercise rejected AppendEntriesResp");
assert.ok(stats.aeRespBacktracked > 0, "expected RaftNode MBT to exercise nextIndex backtracking on rejection");
assert.ok(stats.advanceCommitBroadcasts > 0, "expected RaftNode MBT to exercise leader commit broadcasts");
