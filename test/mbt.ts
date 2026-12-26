/**
 * Lossless `quint-connect` Model-Based Testing (`lemmascript-quint/connect`)
 * for `raft-lemmascript`.
 *
 * Replays Quint `--mbt` ITF traces from `specs/raft.qnt` step-by-step against
 * the real TypeScript `RaftCluster` + LemmaScript-verified `src/raft.ts`,
 * asserting exact canonical equality of all node states and RPC sets after
 * every transition, with 100% action coverage across all 9 Raft actions.
 */

import { existsSync } from "node:fs";
import { delimiter, resolve } from "node:path";
import { pathToFileURL } from "node:url";
import { RaftCluster, type AEReq, type AEResp, type RVReq, type RVResp } from "../src/cluster";
import type { EntryPayload, LogEntry } from "../src/raft";

// Ensure local `node_modules/.bin/quint` is visible to `lemmascript-quint/connect`.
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

function getVar(s: Record<string, unknown>, name: string): unknown {
  return s[name] ?? s[`raft::${name}`];
}

function toNum(v: unknown): number {
  return typeof v === "bigint" ? Number(v) : Number(v);
}

function decodeRVReq(raw: Record<string, unknown>): RVReq {
  return {
    term: toNum(raw.term),
    from: String(raw.from),
    to: String(raw.to),
    lastLogIdx: toNum(raw.lastLogIdx),
    lastLogTerm: toNum(raw.lastLogTerm),
  };
}

function decodeRVResp(raw: Record<string, unknown>): RVResp {
  return {
    term: toNum(raw.term),
    from: String(raw.from),
    to: String(raw.to),
    granted: Boolean(raw.granted),
  };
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

function decodeAEReq(raw: Record<string, unknown>): AEReq {
  const entries = (raw.entries as Record<string, unknown>[]).map(e => ({
    term: toNum(e.term),
    payload: decodePayload(e.payload as Record<string, unknown>),
  }));
  return {
    term: toNum(raw.term),
    from: String(raw.from),
    to: String(raw.to),
    prevLogIdx: toNum(raw.prevLogIdx),
    prevLogTerm: toNum(raw.prevLogTerm),
    entries,
    leaderCommit: toNum(raw.leaderCommit),
  };
}

function decodeAEResp(raw: Record<string, unknown>): AEResp {
  return {
    term: toNum(raw.term),
    from: String(raw.from),
    to: String(raw.to),
    success: Boolean(raw.success),
    matchIdx: toNum(raw.matchIdx),
  };
}

function projectClusterState(cluster: RaftCluster) {
  const nodesMap = new Map<string, unknown>();
  for (const [id, n] of cluster.nodes.entries()) {
    const matchMap = new Map<string, bigint>();
    for (const [peer, idx] of n.matchIndex.entries()) {
      matchMap.set(peer, BigInt(idx));
    }
    nodesMap.set(id, {
      currentTerm: BigInt(n.currentTerm),
      votedFor: n.votedFor,
      log: n.log.map(projectLogEntry),
      role: n.role,
      commitIndex: BigInt(n.commitIndex),
      votesGranted: new Set(n.votesGranted),
      matchIndex: matchMap,
    });
  }

  const rvReqs = new Set(
    [...cluster.rvReqs.values()].map(r => ({
      term: BigInt(r.term),
      from: r.from,
      to: r.to,
      lastLogIdx: BigInt(r.lastLogIdx),
      lastLogTerm: BigInt(r.lastLogTerm),
    })),
  );
  const rvResps = new Set(
    [...cluster.rvResps.values()].map(r => ({
      term: BigInt(r.term),
      from: r.from,
      to: r.to,
      granted: r.granted,
    })),
  );
  const aeReqs = new Set(
    [...cluster.aeReqs.values()].map(r => ({
      term: BigInt(r.term),
      from: r.from,
      to: r.to,
      prevLogIdx: BigInt(r.prevLogIdx),
      prevLogTerm: BigInt(r.prevLogTerm),
      entries: r.entries.map(projectLogEntry),
      leaderCommit: BigInt(r.leaderCommit),
    })),
  );
  const aeResps = new Set(
    [...cluster.aeResps.values()].map(r => ({
      term: BigInt(r.term),
      from: r.from,
      to: r.to,
      success: r.success,
      matchIdx: BigInt(r.matchIdx),
    })),
  );

  return { nodes: nodesMap, rvReqs, rvResps, aeReqs, aeResps };
}

const report = await runQuintMBT({
  spec: "specs/raft.qnt",
  main: "raft",
  nTraces: 60,
  maxSteps: 35,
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
    const cluster = new RaftCluster({ nodeIds: ["s1", "s2", "s3"], maxTerm: 6, maxLog: 3 });
    return {
      step(action: string, picks: Record<string, unknown>) {
        switch (action) {
          case "init":
            cluster.reset();
            break;
          case "timeout":
            cluster.timeout(String(picks.id));
            break;
          case "deliverRequestVote":
            cluster.deliverRequestVote(decodeRVReq(picks.req as Record<string, unknown>));
            break;
          case "deliverVoteResponse":
            cluster.deliverVoteResponse(decodeRVResp(picks.resp as Record<string, unknown>));
            break;
          case "clientRequest":
            cluster.clientRequest(String(picks.id), String(picks.cmd));
            break;
          case "sendAppendEntries":
            cluster.sendAppendEntries(
              String(picks.leader),
              String(picks.target),
              toNum(picks.prevIdx),
            );
            break;
          case "deliverAppendEntries":
            cluster.deliverAppendEntries(decodeAEReq(picks.req as Record<string, unknown>));
            break;
          case "deliverAppendResponse":
            cluster.deliverAppendResponse(decodeAEResp(picks.resp as Record<string, unknown>));
            break;
          case "advanceCommit":
            cluster.advanceCommit(String(picks.id));
            break;
          case "restart":
            cluster.restart(String(picks.id));
            break;
          default:
            throw new Error(`Unknown Quint action: ${action}`);
        }
        const inv = cluster.checkInvariants();
        if (!inv.allOk) {
          throw new Error(`Runtime Raft invariant violated after ${action}: ${JSON.stringify(inv)}`);
        }
      },
      getState() {
        return projectClusterState(cluster);
      },
    };
  },
  extractSpecState(decoded: Record<string, unknown>) {
    return {
      nodes: getVar(decoded, "nodes"),
      rvReqs: getVar(decoded, "rvReqs"),
      rvResps: getVar(decoded, "rvResps"),
      aeReqs: getVar(decoded, "aeReqs"),
      aeResps: getVar(decoded, "aeResps"),
    };
  },
});

console.log(
  `ok   quint-connect MBT: replayed ${report.tracesReplayed} traces (${report.totalSteps} verified steps) against real RaftCluster + verified src/raft.ts`,
);
console.log("     action coverage:", JSON.stringify(report.actionCounts, null, 2));
