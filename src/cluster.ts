/**
 * Runnable TypeScript Raft Cluster Engine.
 *
 * Delegates every consensus decision (vote admission, quorum math, log
 * reconciliation, Figure 8 commit rule, follower commit advancement, and
 * invariant predicates) directly to the LemmaScript/Dafny-verified core in
 * `src/raft.ts`.
 *
 * Designed for:
 *   1. Exact step-by-step `quint-connect` MBT conformance against `specs/raft.qnt`.
 *   2. Arbitrary cluster sizes (3, 5, 7+ nodes) and arbitrary log lengths.
 *   3. Interactive network-partition & Figure 8 fault-injection visualization.
 */

import {
  advanceFollowerCommit,
  canAcceptAppend,
  canGrantVote,
  computeCommitIndex,
  countReplicatedAt,
  isQuorum,
  isTermMonotonic,
  lastLogIndex,
  lastLogTerm,
  logEntryEquals,
  logsAgreeUpTo,
  mergeLog,
  termAt,
  type LogEntry,
  type Role,
} from "./raft";
import { cloneEntry, commandEntry } from "./codec";

function formatEntryPayload(e: LogEntry): string {
  switch (e.payload.tag) {
    case "command":
      return e.payload.command;
    case "noop":
      return "noop";
    case "config":
      return e.payload.inJoint
        ? `C_joint(${e.payload.oldMembers.join(",")}|${e.payload.newMembers.join(",")})`
        : `C(${e.payload.oldMembers.join(",")})`;
  }
}

export interface NodeState {
  currentTerm: number;
  votedFor: string;
  log: LogEntry[];
  role: Role;
  commitIndex: number;
  votesGranted: Set<string>;
  matchIndex: Map<string, number>;
}

export interface RVReq {
  term: number;
  from: string;
  to: string;
  lastLogIdx: number;
  lastLogTerm: number;
}

export interface RVResp {
  term: number;
  from: string;
  to: string;
  granted: boolean;
}

export interface AEReq {
  term: number;
  from: string;
  to: string;
  prevLogIdx: number;
  prevLogTerm: number;
  entries: LogEntry[];
  leaderCommit: number;
}

export interface AEResp {
  term: number;
  from: string;
  to: string;
  success: boolean;
  matchIdx: number;
}

export interface InvariantStatus {
  electionSafety: boolean;
  logMatching: boolean;
  leaderCompleteness: boolean;
  stateMachineSafety: boolean;
  allOk: boolean;
  figure8Guarded: boolean;
  conflictDetail?: string;
}

export interface RaftClusterOptions {
  nodeIds?: string[];
  maxTerm?: number;
  maxLog?: number;
  /**
   * Educational fault-injection flag ONLY (default: false).
   * When true, drops the Raft Figure 8 current-term rule (`entry.term === currentTerm`)
   * so interactive demos and negative tests can witness the live safety violation.
   */
  disableFigure8Rule?: boolean;
}

function keyRVReq(m: RVReq): string {
  return JSON.stringify([m.term, m.from, m.to, m.lastLogIdx, m.lastLogTerm]);
}

function keyRVResp(m: RVResp): string {
  return JSON.stringify([m.term, m.from, m.to, m.granted]);
}

function keyAEReq(m: AEReq): string {
  return JSON.stringify([m.term, m.from, m.to, m.prevLogIdx, m.prevLogTerm, m.entries, m.leaderCommit]);
}

function keyAEResp(m: AEResp): string {
  return JSON.stringify([m.term, m.from, m.to, m.success, m.matchIdx]);
}

export class RaftCluster {
  readonly nodeIds: string[];
  readonly maxTerm: number;
  readonly maxLog: number;
  readonly disableFigure8Rule: boolean;

  readonly nodes = new Map<string, NodeState>();
  readonly rvReqs = new Map<string, RVReq>();
  readonly rvResps = new Map<string, RVResp>();
  readonly aeReqs = new Map<string, AEReq>();
  readonly aeResps = new Map<string, AEResp>();

  // Ghost safety trackers mirroring `specs/raft.qnt`
  readonly leadersByTerm = new Map<number, Set<string>>();
  readonly committedEntry = new Map<number, LogEntry>();
  readonly committedTerm = new Map<number, number>();
  commitConflict = false;
  conflictDetail: string | undefined;
  figure8Guarded = false;

  constructor(options: RaftClusterOptions = {}) {
    this.nodeIds = options.nodeIds ?? ["s1", "s2", "s3"];
    this.maxTerm = options.maxTerm ?? Number.POSITIVE_INFINITY;
    this.maxLog = options.maxLog ?? Number.POSITIVE_INFINITY;
    this.disableFigure8Rule = options.disableFigure8Rule ?? false;
    this.reset();
  }

  private zeroMatch(): Map<string, number> {
    return new Map(this.nodeIds.map(id => [id, 0]));
  }

  reset(): void {
    this.nodes.clear();
    for (const id of this.nodeIds) {
      this.nodes.set(id, {
        currentTerm: 0,
        votedFor: "",
        log: [],
        role: "follower",
        commitIndex: 0,
        votesGranted: new Set(),
        matchIndex: this.zeroMatch(),
      });
    }
    this.rvReqs.clear();
    this.rvResps.clear();
    this.aeReqs.clear();
    this.aeResps.clear();
    this.leadersByTerm.clear();
    this.committedEntry.clear();
    this.committedTerm.clear();
    this.commitConflict = false;
    this.conflictDetail = undefined;
    this.figure8Guarded = false;
  }

  private getNode(id: string): NodeState {
    const n = this.nodes.get(id);
    if (!n) throw new Error(`Unknown Raft node: ${id}`);
    return n;
  }

  private recordCommits(log: LogEntry[], commitTerm: number, oldCommit: number, newCommit: number): void {
    for (let idx = oldCommit + 1; idx <= newCommit; idx++) {
      const entry = log[idx - 1];
      const existing = this.committedEntry.get(idx);
      if (existing) {
        if (!logEntryEquals(existing, entry)) {
          this.commitConflict = true;
          this.conflictDetail = `State Machine Safety violated at index ${idx}: previously committed (t${existing.term}:${formatEntryPayload(existing)}), now committing (t${entry.term}:${formatEntryPayload(entry)})`;
        }
      } else {
        this.committedEntry.set(idx, cloneEntry(entry));
        this.committedTerm.set(idx, commitTerm);
      }
    }
  }

  private matchList(n: NodeState): number[] {
    return this.nodeIds.map(id => n.matchIndex.get(id) ?? 0);
  }

  private detectFigure8(n: NodeState): boolean {
    if (n.role !== "leader") return false;
    const mList = this.matchList(n);
    for (let idx = n.commitIndex + 1; idx <= n.log.length; idx++) {
      if (
        n.log[idx - 1].term < n.currentTerm &&
        isQuorum(countReplicatedAt(mList, idx), this.nodeIds.length)
      ) {
        return true;
      }
    }
    return false;
  }

  // ── 1. Election timeout ──
  timeout(id: string): boolean {
    const n = this.getNode(id);
    if (n.role === "leader" || n.currentTerm >= this.maxTerm) return false;
    const nextTerm = n.currentTerm + 1;
    n.currentTerm = nextTerm;
    n.votedFor = id;
    n.role = "candidate";
    n.votesGranted = new Set([id]);
    n.matchIndex = this.zeroMatch();

    const lIdx = lastLogIndex(n.log);
    const lTerm = lastLogTerm(n.log);
    for (const peer of this.nodeIds) {
      if (peer === id) continue;
      const req: RVReq = {
        term: nextTerm,
        from: id,
        to: peer,
        lastLogIdx: lIdx,
        lastLogTerm: lTerm,
      };
      this.rvReqs.set(keyRVReq(req), req);
    }
    return true;
  }

  // ── 2. Deliver RequestVote RPC ──
  deliverRequestVote(req: RVReq): RVResp {
    this.rvReqs.delete(keyRVReq(req));
    const n = this.getNode(req.to);
    const grant = canGrantVote(
      n.currentTerm,
      n.votedFor,
      n.log,
      req.term,
      req.from,
      req.lastLogIdx,
      req.lastLogTerm,
    );
    if (req.term > n.currentTerm) {
      n.currentTerm = req.term;
      n.role = "follower";
      n.votedFor = "";
      n.votesGranted = new Set();
      n.matchIndex = this.zeroMatch();
    }
    if (grant && req.term >= n.currentTerm) {
      n.role = "follower";
      n.votedFor = req.from;
      n.votesGranted = new Set();
      n.matchIndex = this.zeroMatch();
    }
    const resp: RVResp = {
      term: n.currentTerm,
      from: req.to,
      to: req.from,
      granted: grant,
    };
    this.rvResps.set(keyRVResp(resp), resp);
    return resp;
  }

  // ── 3. Deliver RequestVote response ──
  deliverVoteResponse(resp: RVResp): boolean {
    this.rvResps.delete(keyRVResp(resp));
    const n = this.getNode(resp.to);
    if (resp.term > n.currentTerm) {
      n.currentTerm = resp.term;
      n.role = "follower";
      n.votedFor = "";
      n.votesGranted = new Set();
      n.matchIndex = this.zeroMatch();
      return true;
    }
    if (n.role === "candidate" && resp.term === n.currentTerm && resp.granted) {
      n.votesGranted.add(resp.from);
      if (isQuorum(n.votesGranted.size, this.nodeIds.length)) {
        n.role = "leader";
        n.matchIndex = this.zeroMatch();
        n.matchIndex.set(resp.to, n.log.length);
        const set = this.leadersByTerm.get(n.currentTerm) ?? new Set<string>();
        set.add(resp.to);
        this.leadersByTerm.set(n.currentTerm, set);
      }
      return true;
    }
    return false;
  }

  // ── 4. Client command submission to leader ──
  clientRequest(leaderId: string, command: string): boolean {
    const n = this.getNode(leaderId);
    if (n.role !== "leader" || n.log.length >= this.maxLog) return false;
    n.log = [...n.log, commandEntry(n.currentTerm, command)];
    n.matchIndex.set(leaderId, n.log.length);
    return true;
  }

  // ── 5. Leader sends AppendEntries (heartbeat or suffix from prevIdx) ──
  sendAppendEntries(leaderId: string, targetId: string, prevIdx: number): AEReq {
    const n = this.getNode(leaderId);
    if (n.role !== "leader") throw new Error(`${leaderId} is not leader`);
    if (leaderId === targetId) throw new Error("Cannot send AppendEntries to self");
    if (prevIdx < 0 || prevIdx > n.log.length) throw new Error(`Invalid prevIdx ${prevIdx}`);
    const req: AEReq = {
      term: n.currentTerm,
      from: leaderId,
      to: targetId,
      prevLogIdx: prevIdx,
      prevLogTerm: termAt(n.log, prevIdx),
      entries: n.log.slice(prevIdx).map(cloneEntry),
      leaderCommit: n.commitIndex,
    };
    this.aeReqs.set(keyAEReq(req), req);
    return req;
  }

  // ── 6. Deliver AppendEntries RPC ──
  deliverAppendEntries(req: AEReq): AEResp {
    const n = this.getNode(req.to);
    const accepted = canAcceptAppend(
      n.currentTerm,
      req.term,
      n.log,
      req.prevLogIdx,
      req.prevLogTerm,
    );
    if (accepted) {
      const nextLog = mergeLog(n.log, req.prevLogIdx, req.entries);
      const oldCommit = Math.min(n.commitIndex, nextLog.length);
      if (n.commitIndex > nextLog.length) {
        this.commitConflict = true;
      }
      const effectiveLeaderCommit = Math.min(req.leaderCommit, req.prevLogIdx + req.entries.length);
      const nextCommit = advanceFollowerCommit(oldCommit, effectiveLeaderCommit, nextLog.length);
      if (req.term > n.currentTerm) {
        n.currentTerm = req.term;
        n.votedFor = "";
      }
      n.role = "follower";
      n.log = nextLog;
      n.commitIndex = nextCommit;
      n.votesGranted = new Set();
      n.matchIndex = this.zeroMatch();
      this.recordCommits(nextLog, n.currentTerm, oldCommit, nextCommit);
      const resp: AEResp = {
        term: n.currentTerm,
        from: req.to,
        to: req.from,
        success: true,
        matchIdx: req.prevLogIdx + req.entries.length,
      };
      this.aeResps.set(keyAEResp(resp), resp);
      return resp;
    }

    if (req.term > n.currentTerm) {
      n.currentTerm = req.term;
      n.votedFor = "";
      n.role = "follower";
      n.votesGranted = new Set();
      n.matchIndex = this.zeroMatch();
    } else if (req.term === n.currentTerm && n.role === "candidate") {
      n.role = "follower";
      n.votesGranted = new Set();
    }
    const resp: AEResp = {
      term: n.currentTerm,
      from: req.to,
      to: req.from,
      success: false,
      matchIdx: 0,
    };
    this.aeResps.set(keyAEResp(resp), resp);
    return resp;
  }

  // ── 7. Deliver AppendEntries response ──
  deliverAppendResponse(resp: AEResp): boolean {
    this.aeResps.delete(keyAEResp(resp));
    const n = this.getNode(resp.to);
    if (resp.term > n.currentTerm) {
      n.currentTerm = resp.term;
      n.role = "follower";
      n.votedFor = "";
      n.votesGranted = new Set();
      n.matchIndex = this.zeroMatch();
      return true;
    }
    if (n.role === "leader" && resp.term === n.currentTerm && resp.success) {
      const cur = n.matchIndex.get(resp.from) ?? 0;
      if (resp.matchIdx > cur) {
        n.matchIndex.set(resp.from, resp.matchIdx);
      }
      if (this.detectFigure8(n)) {
        this.figure8Guarded = true;
      }
      return true;
    }
    return false;
  }

  // ── 8. Leader advances commitIndex (verified Figure 8 rule, or fault-injected for demo) ──
  advanceCommit(leaderId: string): number {
    const n = this.getNode(leaderId);
    if (n.role !== "leader") return n.commitIndex;
    const mList = this.matchList(n);
    let nextCommit: number;
    if (!this.disableFigure8Rule) {
      nextCommit = computeCommitIndex(
        n.log,
        mList,
        this.nodeIds.length,
        n.currentTerm,
        n.commitIndex,
      );
    } else {
      // Fault-injected buggy commit rule (omits `n.log[idx - 1].term === n.currentTerm`!)
      nextCommit = n.commitIndex;
      for (let idx = n.log.length; idx > n.commitIndex; idx--) {
        if (isQuorum(countReplicatedAt(mList, idx), this.nodeIds.length)) {
          nextCommit = idx;
          break;
        }
      }
    }
    const oldCommit = n.commitIndex;
    n.commitIndex = nextCommit;
    this.recordCommits(n.log, n.currentTerm, oldCommit, nextCommit);
    if (this.detectFigure8(n) && nextCommit === oldCommit) {
      this.figure8Guarded = true;
    }
    return nextCommit;
  }

  // ── 9. Node crash & restart (volatile state wiped, durable state preserved) ──
  restart(id: string): void {
    const n = this.getNode(id);
    n.role = "follower";
    n.commitIndex = 0;
    n.votesGranted = new Set();
    n.matchIndex = this.zeroMatch();
  }

  // ── Live Raft Figure 3 invariant check ──
  checkInvariants(): InvariantStatus {
    let electionSafety = true;
    for (const leaders of this.leadersByTerm.values()) {
      if (leaders.size > 1) {
        electionSafety = false;
        break;
      }
    }

    let logMatching = true;
    for (const id1 of this.nodeIds) {
      const l1 = this.getNode(id1).log;
      if (!isTermMonotonic(l1)) {
        logMatching = false;
        break;
      }
      for (const id2 of this.nodeIds) {
        const l2 = this.getNode(id2).log;
        const minLen = Math.min(l1.length, l2.length);
        for (let i = 0; i < minLen; i++) {
          if (l1[i].term === l2[i].term && !logsAgreeUpTo(l1, l2, i + 1)) {
            logMatching = false;
            break;
          }
        }
      }
    }

    let leaderCompleteness = true;
    let lcDetail: string | undefined;
    for (const id of this.nodeIds) {
      const n = this.getNode(id);
      if (n.role !== "leader") continue;
      for (const [idx, entry] of this.committedEntry.entries()) {
        const cTerm = this.committedTerm.get(idx) ?? 0;
        if (n.currentTerm >= cTerm) {
          if (idx > n.log.length || !logEntryEquals(n.log[idx - 1], entry)) {
            leaderCompleteness = false;
            lcDetail = `Leader ${id} in term ${n.currentTerm} is missing committed index ${idx} (t${entry.term}:${formatEntryPayload(entry)}) from term ${cTerm}!`;
            break;
          }
        }
      }
    }

    let stateMachineSafety = !this.commitConflict;
    for (const id of this.nodeIds) {
      const n = this.getNode(id);
      if (n.commitIndex > n.log.length) {
        stateMachineSafety = false;
        break;
      }
      for (let idx = 1; idx <= n.commitIndex; idx++) {
        const c = this.committedEntry.get(idx);
        if (!c || !logEntryEquals(n.log[idx - 1], c)) {
          stateMachineSafety = false;
          break;
        }
      }
    }

    return {
      electionSafety,
      logMatching,
      leaderCompleteness,
      stateMachineSafety,
      allOk: electionSafety && logMatching && leaderCompleteness && stateMachineSafety,
      figure8Guarded: this.figure8Guarded,
      conflictDetail: this.conflictDetail ?? lcDetail,
    };
  }
}
