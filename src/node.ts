/**
 * Real Sans-I/O `RaftNode` (etcd/raft-style state machine).
 *
 * Implements complete Raft consensus:
 *   - §5 Leader election, randomized election timeouts, periodic heartbeats,
 *     log replication with `nextIndex[]` backtracking and conflict-term hints,
 *     and Figure 8 commit rule.
 *   - §6 Joint-consensus dynamic membership changes (`C_old -> C_old,new -> C_new`).
 *   - §7 Log compaction & `InstallSnapshot` RPC (including Step 6 suffix retention).
 *
 * Every core consensus guard delegates directly to the Dafny-verified functions
 * in `src/raft.ts`. I/O (disk fsync, network RPC delivery, state-machine apply)
 * is cleanly separated via `NodeReady` so the runtime enforces persist-before-send
 * by construction.
 */

import {
  advanceFollowerCommit,
  canAcceptAppend,
  canAcceptSnapshot,
  canCompactLog,
  canGrantVote,
  canStartConfigChange,
  compactLogSuffix,
  computeJointCommitIndex,
  findFirstConflict,
  hasValidMembers,
  installSnapshotSuffix,
  isJointQuorum,
  isLogUpToDate,
  isValidVotingConfig,
  lastConfigOffsetInPrefix,
  mergeLog,
  nextIndexOnReject,
  snapLastLogIndex,
  snapLastLogTerm,
  snapPrevLogMatches,
  snapTermAt,
  type ClusterConfig,
  type EntryPayload,
  type LogEntry,
  type Role,
} from "./raft";
import {
  RPC_PROTOCOL_VERSION,
  WAL_FORMAT_VERSION,
  areValidLogEntries,
  cloneConfig,
  cloneEntry,
  clonePayload,
  commandEntry,
  configEntry,
  configFromPayload,
  decodePersistedState,
  isNonEmptyStringArray,
  isStringArray,
  isValidClusterConfigShape,
  noopEntry,
} from "./codec";
import { clonePersistedState, type PersistedState } from "./storage-memory";

export { RPC_PROTOCOL_VERSION, WAL_FORMAT_VERSION };

export interface IndexedEntry {
  index: number;
  term: number;
  payload: EntryPayload;
}

export type RaftMessage =
  | {
      protocolVersion: number;
      type: "PreVoteReq";
      term: number;
      from: string;
      to: string;
      lastLogIdx: number;
      lastLogTerm: number;
    }
  | {
      protocolVersion: number;
      type: "PreVoteResp";
      term: number;
      from: string;
      to: string;
      granted: boolean;
    }
  | {
      protocolVersion: number;
      type: "RequestVoteReq";
      term: number;
      from: string;
      to: string;
      lastLogIdx: number;
      lastLogTerm: number;
    }
  | {
      protocolVersion: number;
      type: "RequestVoteResp";
      term: number;
      from: string;
      to: string;
      granted: boolean;
    }
  | {
      protocolVersion: number;
      type: "AppendEntriesReq";
      term: number;
      from: string;
      to: string;
      prevLogIdx: number;
      prevLogTerm: number;
      entries: LogEntry[];
      leaderCommit: number;
    }
  | {
      protocolVersion: number;
      type: "AppendEntriesResp";
      term: number;
      from: string;
      to: string;
      success: boolean;
      matchIdx: number;
      conflictTerm: number;
      conflictIndex: number;
    }
  | {
      protocolVersion: number;
      type: "InstallSnapshotReq";
      term: number;
      from: string;
      to: string;
      lastIncludedIndex: number;
      lastIncludedTerm: number;
      data: string;
      config: ClusterConfig;
    }
  | {
      protocolVersion: number;
      type: "InstallSnapshotResp";
      term: number;
      from: string;
      to: string;
      success: boolean;
      matchIdx: number;
    };

export interface NodeReady {
  persist?: PersistedState;
  messages: RaftMessage[];
  committedEntries: IndexedEntry[];
  installedSnapshot?: {
    index: number;
    term: number;
    data: string;
    config: ClusterConfig;
  };
}

export interface RaftNodeOptions {
  id: string;
  /**
   * Known peer IDs. Used as the initial voting cluster alongside `id` ONLY when
   * neither `initialMembers` nor `join` is provided.
   */
  peers?: string[];
  /**
   * Explicit initial voting membership for cluster bootstrap. Pass `[]` (or set
   * `join: true`) for nodes joining an existing cluster so they remain non-voting
   * until a configuration entry (`C_old,new` / `C_new`) or snapshot arrives.
   */
  initialMembers?: string[];
  /** Shorthand for `initialMembers: []` when spawning a node joining an existing cluster. */
  join?: boolean;
  persisted?: PersistedState | null;
  electionTimeoutMin?: number;
  electionTimeoutMax?: number;
  heartbeatInterval?: number;
  /** Raft §8: append a current-term no-op entry on leader election so prior-term entries commit on restart (default: true). */
  appendNoOpOnElection?: boolean;
  /** Raft §9.6: require a non-disruptive Pre-Vote quorum before incrementing term on election timeout (default: true). */
  preVote?: boolean;
  /** Automatically advance leader commitIndex inside AppendEntriesResp / InstallSnapshotResp (default: true). */
  autoAdvanceCommit?: boolean;
  rng?: () => number;
}

function uniqueSorted(ids: string[]): string[] {
  return [...new Set(ids)].sort();
}

export class RaftNode {
  readonly id: string;
  private readonly electionTimeoutMin: number;
  private readonly electionTimeoutMax: number;
  private readonly heartbeatInterval: number;
  private readonly appendNoOpOnElection: boolean;
  private readonly preVote: boolean;
  private readonly autoAdvanceCommit: boolean;
  private readonly rng: () => number;

  // Durable state
  currentTerm = 0;
  votedFor = "";
  snapshotIndex = 0;
  snapshotTerm = 0;
  snapshotData = "";
  snapshotConfig: ClusterConfig;
  log: LogEntry[] = [];

  // Volatile state
  role: Role = "follower";
  leaderId: string | null = null;
  commitIndex = 0;
  lastApplied = 0;
  config: ClusterConfig;
  lastConfigIndex = 0;

  // Candidate / Leader volatile state
  inPreVote = false;
  preVotesGranted = new Set<string>();
  votesGranted = new Set<string>();
  nextIndex = new Map<string, number>();
  matchIndex = new Map<string, number>();
  /** Peers dropped by C_new that still need C_new replicated so they stop campaigning. */
  private catchUpRemovedPeers = new Map<string, number>();
  /** Logical tick of the latest valid contact per peer (for Raft §6 leader-lease RequestVote guard). */
  private peerContactTick = new Map<string, number>();

  // Logical tick counters
  private tickCount = 0;
  private lastLeaderContactTick = -1;
  private quorumGraceUntilTick = 0;
  private electionElapsed = 0;
  private electionTimeout = 10;
  private heartbeatElapsed = 0;

  constructor(options: RaftNodeOptions) {
    if (typeof options.id !== "string" || options.id === "") {
      throw new Error("RaftNode id must be a non-empty string");
    }
    if (options.peers !== undefined && !isNonEmptyStringArray(options.peers)) {
      throw new Error("peers must contain non-empty member IDs");
    }
    this.id = options.id;
    this.electionTimeoutMin = options.electionTimeoutMin ?? 10;
    this.electionTimeoutMax = options.electionTimeoutMax ?? 20;
    this.heartbeatInterval = options.heartbeatInterval ?? 3;
    this.appendNoOpOnElection = options.appendNoOpOnElection ?? true;
    this.preVote = options.preVote ?? true;
    this.autoAdvanceCommit = options.autoAdvanceCommit ?? true;
    this.rng = options.rng ?? Math.random;

    if (!options.join && options.initialMembers !== undefined) {
      if (!isStringArray(options.initialMembers)) {
        throw new Error("initialMembers must be a dense array of non-empty member IDs");
      }
      if (options.initialMembers.length > 0 && !hasValidMembers(options.initialMembers)) {
        throw new Error("initialMembers must contain non-empty, pairwise distinct member IDs");
      }
    }

    const initialMembers = options.join
      ? []
      : options.initialMembers !== undefined
        ? [...options.initialMembers].sort()
        : uniqueSorted([options.id, ...(options.peers ?? [])]);
    if (initialMembers.length > 0 && !hasValidMembers(initialMembers)) {
      throw new Error("initialMembers must contain non-empty, pairwise distinct member IDs");
    }
    this.snapshotConfig = { oldMembers: initialMembers, newMembers: [...initialMembers], inJoint: false };
    this.config = cloneConfig(this.snapshotConfig);

    if (options.persisted) {
      const p = decodePersistedState(options.persisted);
      this.currentTerm = p.currentTerm;
      this.votedFor = p.votedFor;
      this.snapshotIndex = p.snapshotIndex;
      this.snapshotTerm = p.snapshotTerm;
      this.snapshotData = p.snapshotData;
      this.snapshotConfig = p.snapshotConfig;
      this.log = p.log;
      this.commitIndex = p.snapshotIndex;
      this.lastApplied = p.snapshotIndex;
      this.recomputeConfigFromLog();
    }

    this.resetElectionTimer();
  }

  private resetElectionTimer(): void {
    this.electionElapsed = 0;
    const span = Math.max(1, this.electionTimeoutMax - this.electionTimeoutMin + 1);
    this.electionTimeout = this.electionTimeoutMin + Math.floor(this.rng() * span);
  }

  private allConfigMembers(): string[] {
    if (!this.config.inJoint) return uniqueSorted(this.config.oldMembers);
    return uniqueSorted([...this.config.oldMembers, ...this.config.newMembers]);
  }

  private isVotingMember(id: string): boolean {
    if (this.config.oldMembers.includes(id)) return true;
    return this.config.inJoint && this.config.newMembers.includes(id);
  }

  private recomputeConfigFromLog(): void {
    const offset = lastConfigOffsetInPrefix(this.log, this.log.length);
    if (offset >= 0) {
      const cfg = configFromPayload(this.log[offset].payload);
      if (cfg) {
        this.config = cfg;
        this.lastConfigIndex = this.snapshotIndex + offset + 1;
        return;
      }
    }
    this.config = cloneConfig(this.snapshotConfig);
    this.lastConfigIndex = this.snapshotIndex;
  }

  lastLogIndex(): number {
    return snapLastLogIndex(this.snapshotIndex, this.log);
  }

  lastLogTerm(): number {
    return snapLastLogTerm(this.snapshotIndex, this.snapshotTerm, this.log);
  }

  termAt(logicalIndex: number): number {
    return snapTermAt(this.snapshotIndex, this.snapshotTerm, this.log, logicalIndex);
  }

  persistedSnapshot(): PersistedState {
    return clonePersistedState({
      formatVersion: WAL_FORMAT_VERSION,
      currentTerm: this.currentTerm,
      votedFor: this.votedFor,
      snapshotIndex: this.snapshotIndex,
      snapshotTerm: this.snapshotTerm,
      snapshotData: this.snapshotData,
      snapshotConfig: this.snapshotConfig,
      log: this.log.map(cloneEntry),
    });
  }

  private collectNewlyCommitted(): IndexedEntry[] {
    const out: IndexedEntry[] = [];
    while (this.lastApplied < this.commitIndex) {
      this.lastApplied += 1;
      const offset = this.lastApplied - this.snapshotIndex - 1;
      if (offset >= 0 && offset < this.log.length) {
        const entry = this.log[offset];
        out.push({
          index: this.lastApplied,
          term: entry.term,
          payload: clonePayload(entry.payload),
        });
      }
    }
    return out;
  }

  private stepDown(newTerm: number): void {
    this.currentTerm = newTerm;
    this.votedFor = "";
    this.role = "follower";
    this.leaderId = null;
    this.lastLeaderContactTick = -1;
    this.quorumGraceUntilTick = 0;
    this.inPreVote = false;
    this.preVotesGranted.clear();
    this.votesGranted.clear();
    this.nextIndex.clear();
    this.matchIndex.clear();
    this.catchUpRemovedPeers.clear();
    this.peerContactTick.clear();
  }

  private stepDownToFollower(): void {
    this.role = "follower";
    this.leaderId = null;
    this.lastLeaderContactTick = -1;
    this.quorumGraceUntilTick = 0;
    this.inPreVote = false;
    this.preVotesGranted.clear();
    this.votesGranted.clear();
    this.nextIndex.clear();
    this.matchIndex.clear();
    this.catchUpRemovedPeers.clear();
    this.peerContactTick.clear();
    this.resetElectionTimer();
  }

  private quorumCheckWindow(): number {
    return Math.max(this.electionTimeoutMax, this.heartbeatInterval * 2);
  }

  private hasQuorumContact(windowTicks: number): boolean {
    if (this.config.oldMembers.length === 0) return false;
    if (this.config.inJoint && this.config.newMembers.length === 0) return false;
    let oldFresh = 0;
    for (const m of this.config.oldMembers) {
      if (m === this.id) {
        oldFresh += 1;
      } else {
        const t = this.peerContactTick.get(m);
        if (t !== undefined && this.tickCount - t < windowTicks) oldFresh += 1;
      }
    }
    let newFresh = 0;
    for (const m of this.config.newMembers) {
      if (m === this.id) {
        newFresh += 1;
      } else {
        const t = this.peerContactTick.get(m);
        if (t !== undefined && this.tickCount - t < windowTicks) newFresh += 1;
      }
    }
    return isJointQuorum(
      oldFresh,
      this.config.oldMembers.length,
      newFresh,
      this.config.newMembers.length,
      this.config.inJoint,
    );
  }

  private initLeaderState(): boolean {
    this.role = "leader";
    this.leaderId = this.id;
    this.heartbeatElapsed = 0;
    this.lastLeaderContactTick = -1;
    this.catchUpRemovedPeers.clear();
    this.peerContactTick.clear();
    let dirty = false;
    const prevLastIdx = this.lastLogIndex();
    if (this.appendNoOpOnElection) {
      // Raft §8: commit a current-term no-op on election so prior-term entries become visible after restart.
      this.log = [...this.log, noopEntry(this.currentTerm)];
      dirty = true;
    }
    const lastIdx = this.lastLogIndex();
    this.nextIndex.clear();
    this.matchIndex.clear();
    for (const member of this.allConfigMembers()) {
      this.nextIndex.set(member, member === this.id ? lastIdx + 1 : prevLastIdx + 1);
      this.matchIndex.set(member, member === this.id ? lastIdx : 0);
    }
    // Seed quorum contact from the voters that just elected this leader (refreshed by AppendEntriesResp).
    for (const voter of this.votesGranted) {
      this.peerContactTick.set(voter, this.tickCount);
    }
    this.peerContactTick.set(this.id, this.tickCount);
    this.quorumGraceUntilTick = this.tickCount + this.quorumCheckWindow();
    return dirty;
  }

  private ensurePeerTracked(peer: string): void {
    if (!this.nextIndex.has(peer)) {
      this.nextIndex.set(peer, this.lastLogIndex() + 1);
    }
    if (!this.matchIndex.has(peer)) {
      this.matchIndex.set(peer, peer === this.id ? this.lastLogIndex() : 0);
    }
  }

  private buildReplicationMsg(peer: string): RaftMessage {
    this.ensurePeerTracked(peer);
    const nextIdx = this.nextIndex.get(peer) ?? 1;
    if (nextIdx <= this.snapshotIndex) {
      return {
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: "InstallSnapshotReq",
        term: this.currentTerm,
        from: this.id,
        to: peer,
        lastIncludedIndex: this.snapshotIndex,
        lastIncludedTerm: this.snapshotTerm,
        data: this.snapshotData,
        config: cloneConfig(this.snapshotConfig),
      };
    }
    const prevLogIdx = nextIdx - 1;
    const prevLogTerm = this.termAt(prevLogIdx);
    const sliceStart = prevLogIdx - this.snapshotIndex;
    const entries = this.log.slice(sliceStart).map(cloneEntry);
    return {
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "AppendEntriesReq",
      term: this.currentTerm,
      from: this.id,
      to: peer,
      prevLogIdx,
      prevLogTerm,
      entries,
      leaderCommit: this.commitIndex,
    };
  }

  private broadcastAppendEntries(): RaftMessage[] {
    const msgs: RaftMessage[] = [];
    const targets = uniqueSorted([...this.allConfigMembers(), ...this.catchUpRemovedPeers.keys()]);
    for (const peer of targets) {
      if (peer === this.id) continue;
      msgs.push(this.buildReplicationMsg(peer));
    }
    return msgs;
  }

  /**
   * Raft §6 (Disruptive servers + CheckQuorum): true while this node has heard
   * from a current leader (or, as leader, from a quorum of its current
   * configuration) within its check window. Inactive when `tick()` has never been called.
   */
  private hasActiveLeaderLease(): boolean {
    if (this.tickCount === 0) return false;
    if (this.role === "leader") {
      return this.hasQuorumContact(this.quorumCheckWindow());
    }
    return (
      this.role === "follower" &&
      this.leaderId !== null &&
      this.lastLeaderContactTick >= 0 &&
      this.tickCount - this.lastLeaderContactTick < this.electionTimeoutMin
    );
  }

  private hasQuorumInSet(voters: ReadonlySet<string>): boolean {
    if (!isValidVotingConfig(this.config)) return false;
    let oldVotes = 0;
    for (const m of this.config.oldMembers) {
      if (voters.has(m)) oldVotes += 1;
    }
    let newVotes = oldVotes;
    let newSize = this.config.oldMembers.length;
    if (this.config.inJoint) {
      newVotes = 0;
      for (const m of this.config.newMembers) {
        if (voters.has(m)) newVotes += 1;
      }
      newSize = this.config.newMembers.length;
    }
    return isJointQuorum(
      oldVotes,
      this.config.oldMembers.length,
      newVotes,
      newSize,
      this.config.inJoint,
    );
  }

  private hasVoteQuorum(): boolean {
    return this.hasQuorumInSet(this.votesGranted);
  }

  private hasPreVoteQuorum(): boolean {
    return this.hasQuorumInSet(this.preVotesGranted);
  }

  private advanceLeaderCommit(messages: RaftMessage[]): boolean {
    if (this.role !== "leader" || !isValidVotingConfig(this.config)) return false;
    this.matchIndex.set(this.id, this.lastLogIndex());

    const relOldMatches = this.config.oldMembers.map(m =>
      Math.max(0, (this.matchIndex.get(m) ?? 0) - this.snapshotIndex),
    );
    const relNewMatches = this.config.inJoint
      ? this.config.newMembers.map(m =>
          Math.max(0, (this.matchIndex.get(m) ?? 0) - this.snapshotIndex),
        )
      : relOldMatches;
    const newSize = this.config.inJoint ? this.config.newMembers.length : this.config.oldMembers.length;
    const relCommit = Math.max(0, this.commitIndex - this.snapshotIndex);

    const nextRel = computeJointCommitIndex(
      this.log,
      relOldMatches,
      this.config.oldMembers.length,
      relNewMatches,
      newSize,
      this.config.inJoint,
      this.currentTerm,
      relCommit,
    );
    const nextCommit = this.snapshotIndex + nextRel;
    let persistedDirty = false;
    if (nextCommit > this.commitIndex) {
      this.commitIndex = nextCommit;
      // Raft §6: Once C_old,new commits, leader automatically appends C_new!
      if (this.config.inJoint && this.commitIndex >= this.lastConfigIndex) {
        const prevMembers = uniqueSorted([...this.config.oldMembers, ...this.config.newMembers]);
        const finalCfg: ClusterConfig = {
          oldMembers: [...this.config.newMembers],
          newMembers: [...this.config.newMembers],
          inJoint: false,
        };
        this.log = [...this.log, configEntry(this.currentTerm, finalCfg)];
        this.recomputeConfigFromLog();
        const cNewIndex = this.lastLogIndex();
        this.matchIndex.set(this.id, cNewIndex);
        for (const m of this.allConfigMembers()) this.ensurePeerTracked(m);
        // Keep replicating C_new to removed peers until they acknowledge cNewIndex so they retire cleanly.
        for (const prev of prevMembers) {
          if (prev !== this.id && !this.isVotingMember(prev)) {
            this.catchUpRemovedPeers.set(prev, cNewIndex);
            this.ensurePeerTracked(prev);
          }
        }
        persistedDirty = true;
        // If C_new shrinks to a single-node cluster containing only this leader, commit C_new immediately.
        if (this.config.oldMembers.length === 1 && this.isVotingMember(this.id)) {
          this.advanceLeaderCommit(messages);
          return persistedDirty;
        }
      } else if (!this.config.inJoint && this.commitIndex >= this.lastConfigIndex && !this.isVotingMember(this.id)) {
        // Notify C_new members of the committed C_new index before stepping down.
        messages.push(...this.broadcastAppendEntries());
        // Raft §6: Leader not in C_new steps down once C_new is committed.
        this.stepDownToFollower();
        return persistedDirty;
      }
      messages.push(...this.broadcastAppendEntries());
    }
    return persistedDirty;
  }

  // ── Public API: Logical Tick ──
  tick(): NodeReady {
    this.tickCount += 1;
    if (this.role === "leader") {
      const checkWindow = this.quorumCheckWindow();
      if (this.tickCount >= this.quorumGraceUntilTick && !this.hasQuorumContact(checkWindow)) {
        // Raft §6 CheckQuorum: a leader without quorum contact must step down so
        // it stops sending heartbeats and renewing followers' leader leases.
        this.stepDownToFollower();
        return { messages: [], committedEntries: [] };
      }
      this.heartbeatElapsed += 1;
      if (this.heartbeatElapsed >= this.heartbeatInterval) {
        this.heartbeatElapsed = 0;
        return { messages: this.broadcastAppendEntries(), committedEntries: [] };
      }
      return { messages: [], committedEntries: [] };
    }

    if (!this.isVotingMember(this.id)) {
      return { messages: [], committedEntries: [] };
    }

    this.electionElapsed += 1;
    if (this.electionElapsed >= this.electionTimeout) {
      return this.preVote ? this.startPreVote() : this.startElection();
    }
    return { messages: [], committedEntries: [] };
  }

  /**
   * Raft §9.6 Pre-Vote phase: check whether a voting quorum would grant a vote
   * for `currentTerm + 1` BEFORE incrementing `currentTerm`, persisting, or
   * disrupting peers' election timers.
   */
  startPreVote(): NodeReady {
    if (!this.isVotingMember(this.id)) {
      return { messages: [], committedEntries: [] };
    }
    this.role = "follower";
    this.leaderId = null;
    this.inPreVote = true;
    this.preVotesGranted = new Set([this.id]);
    this.resetElectionTimer();

    if (this.hasPreVoteQuorum()) {
      this.inPreVote = false;
      this.preVotesGranted.clear();
      return this.startElection();
    }

    const nextTerm = this.currentTerm + 1;
    const lastIdx = this.lastLogIndex();
    const lastTerm = this.lastLogTerm();
    const messages: RaftMessage[] = [];
    for (const peer of this.allConfigMembers()) {
      if (peer === this.id) continue;
      messages.push({
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: "PreVoteReq",
        term: nextTerm,
        from: this.id,
        to: peer,
        lastLogIdx: lastIdx,
        lastLogTerm: lastTerm,
      });
    }
    return { messages, committedEntries: [] };
  }

  startElection(): NodeReady {
    if (!this.isVotingMember(this.id)) {
      return { messages: [], committedEntries: [] };
    }
    this.inPreVote = false;
    this.preVotesGranted.clear();
    this.currentTerm += 1;
    this.role = "candidate";
    this.leaderId = null;
    this.votedFor = this.id;
    this.votesGranted = new Set([this.id]);
    this.resetElectionTimer();

    const messages: RaftMessage[] = [];
    // Single-node cluster wins immediately
    if (this.hasVoteQuorum()) {
      this.initLeaderState();
      messages.push(...this.broadcastAppendEntries());
      if (this.autoAdvanceCommit) {
        this.advanceLeaderCommit(messages);
      }
      return {
        persist: this.persistedSnapshot(),
        messages,
        committedEntries: this.collectNewlyCommitted(),
      };
    }

    const lastIdx = this.lastLogIndex();
    const lastTerm = this.lastLogTerm();
    for (const peer of this.allConfigMembers()) {
      if (peer === this.id) continue;
      messages.push({
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: "RequestVoteReq",
        term: this.currentTerm,
        from: this.id,
        to: peer,
        lastLogIdx: lastIdx,
        lastLogTerm: lastTerm,
      });
    }
    return { persist: this.persistedSnapshot(), messages, committedEntries: [] };
  }

  /** Explicitly run leader commit advancement (useful when `autoAdvanceCommit: false`). */
  advanceCommit(): NodeReady {
    const messages: RaftMessage[] = [];
    const dirty = this.advanceLeaderCommit(messages);
    return {
      persist: dirty ? this.persistedSnapshot() : undefined,
      messages,
      committedEntries: this.collectNewlyCommitted(),
    };
  }

  // ── Public API: Client Command Proposal ──
  propose(command: string): { ok: boolean; index?: number; leaderId: string | null; ready: NodeReady } {
    if (this.role !== "leader") {
      return { ok: false, leaderId: this.leaderId, ready: { messages: [], committedEntries: [] } };
    }
    this.log = [...this.log, commandEntry(this.currentTerm, command)];
    const idx = this.lastLogIndex();
    this.matchIndex.set(this.id, idx);
    const messages = this.broadcastAppendEntries();
    // Single-node cluster can commit immediately
    if (this.autoAdvanceCommit) {
      this.advanceLeaderCommit(messages);
    }
    return {
      ok: true,
      index: idx,
      leaderId: this.id,
      ready: {
        persist: this.persistedSnapshot(),
        messages,
        committedEntries: this.collectNewlyCommitted(),
      },
    };
  }

  // ── Public API: Joint-Consensus Membership Change (§6) ──
  proposeConfigChange(newMembers: string[]): { ok: boolean; reason?: string; ready: NodeReady } {
    if (!isStringArray(newMembers) || !hasValidMembers(newMembers)) {
      return {
        ok: false,
        reason: "Cluster membership must be non-empty with distinct non-blank member IDs",
        ready: { messages: [], committedEntries: [] },
      };
    }
    const clean = [...newMembers].sort();
    if (!canStartConfigChange(this.role === "leader", this.config.inJoint, this.commitIndex, this.lastConfigIndex)) {
      return {
        ok: false,
        reason: "Cannot start config change (not leader, already in joint config, or previous config uncommitted)",
        ready: { messages: [], committedEntries: [] },
      };
    }
    const jointCfg: ClusterConfig = {
      oldMembers: [...this.config.oldMembers],
      newMembers: clean,
      inJoint: true,
    };
    this.log = [...this.log, configEntry(this.currentTerm, jointCfg)];
    this.recomputeConfigFromLog();
    this.matchIndex.set(this.id, this.lastLogIndex());
    for (const m of this.allConfigMembers()) this.ensurePeerTracked(m);
    this.quorumGraceUntilTick = Math.max(this.quorumGraceUntilTick, this.tickCount + this.quorumCheckWindow());
    const messages = this.broadcastAppendEntries();
    if (this.autoAdvanceCommit) {
      this.advanceLeaderCommit(messages);
    }
    return {
      ok: true,
      ready: {
        persist: this.persistedSnapshot(),
        messages,
        committedEntries: this.collectNewlyCommitted(),
      },
    };
  }

  // ── Public API: Local Log Compaction / Snapshot (§7) ──
  compact(
    compactTo: number,
    snapshotData: string,
    snapshotAppliedIndex: number,
  ): { ok: boolean; ready: NodeReady } {
    if (
      !Number.isInteger(compactTo) ||
      !Number.isInteger(snapshotAppliedIndex) ||
      snapshotAppliedIndex < 0 ||
      !canCompactLog(
        this.snapshotIndex,
        this.commitIndex,
        this.lastApplied,
        snapshotAppliedIndex,
        this.snapshotConfig,
        this.log,
        compactTo,
      )
    ) {
      return { ok: false, ready: { messages: [], committedEntries: [] } };
    }
    const newSnapTerm = snapTermAt(this.snapshotIndex, this.snapshotTerm, this.log, compactTo);
    const count = compactTo - this.snapshotIndex;
    const cfgOffset = lastConfigOffsetInPrefix(this.log, count);
    const cfg = cfgOffset >= 0 ? configFromPayload(this.log[cfgOffset].payload)! : cloneConfig(this.snapshotConfig);
    this.log = compactLogSuffix(this.snapshotIndex, this.log, compactTo);
    this.snapshotIndex = compactTo;
    this.snapshotTerm = newSnapTerm;
    this.snapshotData = snapshotData;
    this.snapshotConfig = cfg;
    this.recomputeConfigFromLog();
    return {
      ok: true,
      ready: { persist: this.persistedSnapshot(), messages: [], committedEntries: [] },
    };
  }

  // ── Public API: Inbound RPC Handler ──
  stepMessage(msg: RaftMessage): NodeReady {
    if (msg.protocolVersion !== RPC_PROTOCOL_VERSION) {
      // Fail closed on mixed-version / unversioned RPCs without mutating consensus state.
      if (msg.type === "AppendEntriesReq") {
        return {
          messages: [
            {
              protocolVersion: RPC_PROTOCOL_VERSION,
              type: "AppendEntriesResp",
              term: this.currentTerm,
              from: this.id,
              to: msg.from,
              success: false,
              matchIdx: 0,
              conflictTerm: 0,
              conflictIndex: Math.max(1, this.lastLogIndex() + 1),
            },
          ],
          committedEntries: [],
        };
      }
      if (msg.type === "InstallSnapshotReq") {
        return {
          messages: [
            {
              protocolVersion: RPC_PROTOCOL_VERSION,
              type: "InstallSnapshotResp",
              term: this.currentTerm,
              from: this.id,
              to: msg.from,
              success: false,
              matchIdx: 0,
            },
          ],
          committedEntries: [],
        };
      }
      if (msg.type === "RequestVoteReq" || msg.type === "PreVoteReq") {
        return {
          messages: [
            {
              protocolVersion: RPC_PROTOCOL_VERSION,
              type: msg.type === "PreVoteReq" ? "PreVoteResp" : "RequestVoteResp",
              term: this.currentTerm,
              from: this.id,
              to: msg.from,
              granted: false,
            },
          ],
          committedEntries: [],
        };
      }
      return { messages: [], committedEntries: [] };
    }
    switch (msg.type) {
      case "PreVoteReq":
        return this.handlePreVoteReq(msg);
      case "PreVoteResp":
        return this.handlePreVoteResp(msg);
      case "RequestVoteReq":
        return this.handleRequestVoteReq(msg);
      case "RequestVoteResp":
        return this.handleRequestVoteResp(msg);
      case "AppendEntriesReq":
        return this.handleAppendEntriesReq(msg);
      case "AppendEntriesResp":
        return this.handleAppendEntriesResp(msg);
      case "InstallSnapshotReq":
        return this.handleInstallSnapshotReq(msg);
      case "InstallSnapshotResp":
        return this.handleInstallSnapshotResp(msg);
    }
  }

  private handlePreVoteReq(msg: Extract<RaftMessage, { type: "PreVoteReq" }>): NodeReady {
    // Raft §9.6: Pre-Vote NEVER mutates currentTerm, votedFor, or election timers.
    const upToDate = isLogUpToDate(
      msg.lastLogTerm,
      msg.lastLogIdx,
      this.lastLogTerm(),
      this.lastLogIndex(),
    );
    const termAllows =
      msg.term > this.currentTerm ||
      (msg.term === this.currentTerm && (this.votedFor === "" || this.votedFor === msg.from));
    const grant = !this.hasActiveLeaderLease() && termAllows && upToDate;
    return {
      messages: [
        {
          protocolVersion: RPC_PROTOCOL_VERSION,
          type: "PreVoteResp",
          term: grant ? msg.term : this.currentTerm,
          from: this.id,
          to: msg.from,
          granted: grant,
        },
      ],
      committedEntries: [],
    };
  }

  private handlePreVoteResp(msg: Extract<RaftMessage, { type: "PreVoteResp" }>): NodeReady {
    if (!this.inPreVote || this.role !== "follower") {
      return { messages: [], committedEntries: [] };
    }
    if (!msg.granted) {
      if (msg.term > this.currentTerm && !this.hasActiveLeaderLease() && this.isVotingMember(msg.from)) {
        this.stepDown(msg.term);
        return { persist: this.persistedSnapshot(), messages: [], committedEntries: [] };
      }
      return { messages: [], committedEntries: [] };
    }
    if (msg.term === this.currentTerm + 1) {
      this.preVotesGranted.add(msg.from);
      if (this.hasPreVoteQuorum()) {
        this.inPreVote = false;
        this.preVotesGranted.clear();
        return this.startElection();
      }
    }
    return { messages: [], committedEntries: [] };
  }

  private handleRequestVoteReq(msg: Extract<RaftMessage, { type: "RequestVoteReq" }>): NodeReady {
    if (this.hasActiveLeaderLease()) {
      // Raft §6 (Disruptive servers): disregard RequestVote within minimum election
      // timeout of hearing from a current leader — do not update term or grant vote.
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "RequestVoteResp",
            term: this.currentTerm,
            from: this.id,
            to: msg.from,
            granted: false,
          },
        ],
        committedEntries: [],
      };
    }

    let dirty = false;
    // Snapshot-aware vote check matching `canGrantVote` + `isLogUpToDate`
    const upToDate = isLogUpToDate(
      msg.lastLogTerm,
      msg.lastLogIdx,
      this.lastLogTerm(),
      this.lastLogIndex(),
    );
    const grant =
      this.snapshotIndex === 0
        ? canGrantVote(
            this.currentTerm,
            this.votedFor,
            this.log,
            msg.term,
            msg.from,
            msg.lastLogIdx,
            msg.lastLogTerm,
          )
        : msg.term >= this.currentTerm &&
          (msg.term > this.currentTerm || this.votedFor === "" || this.votedFor === msg.from) &&
          upToDate;

    if (msg.term > this.currentTerm) {
      this.stepDown(msg.term);
      dirty = true;
    }
    if (grant) {
      this.role = "follower";
      this.inPreVote = false;
      this.preVotesGranted.clear();
      this.votedFor = msg.from;
      this.resetElectionTimer();
      dirty = true;
    }

    const resp: RaftMessage = {
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "RequestVoteResp",
      term: this.currentTerm,
      from: this.id,
      to: msg.from,
      granted: grant,
    };
    return {
      persist: dirty ? this.persistedSnapshot() : undefined,
      messages: [resp],
      committedEntries: [],
    };
  }

  private handleRequestVoteResp(msg: Extract<RaftMessage, { type: "RequestVoteResp" }>): NodeReady {
    if (msg.term > this.currentTerm) {
      this.stepDown(msg.term);
      return { persist: this.persistedSnapshot(), messages: [], committedEntries: [] };
    }
    if (this.role === "candidate" && msg.term === this.currentTerm && msg.granted) {
      this.votesGranted.add(msg.from);
      if (this.hasVoteQuorum()) {
        const noopDirty = this.initLeaderState();
        const messages = this.broadcastAppendEntries();
        const commitDirty = this.autoAdvanceCommit ? this.advanceLeaderCommit(messages) : false;
        return {
          persist: noopDirty || commitDirty ? this.persistedSnapshot() : undefined,
          messages,
          committedEntries: this.collectNewlyCommitted(),
        };
      }
    }
    return { messages: [], committedEntries: [] };
  }

  private handleAppendEntriesReq(msg: Extract<RaftMessage, { type: "AppendEntriesReq" }>): NodeReady {
    // Reject mixed-version / untagged RPC entries (missing valid semantic EntryPayload)
    // fail-closed before mutating term, lease, or log state.
    if (!areValidLogEntries(msg.entries)) {
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "AppendEntriesResp",
            term: this.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
            conflictTerm: 0,
            conflictIndex: Math.max(1, this.lastLogIndex() + 1),
          },
        ],
        committedEntries: [],
      };
    }

    let dirty = false;
    if (msg.term > this.currentTerm) {
      this.stepDown(msg.term);
      dirty = true;
    }
    if (msg.term < this.currentTerm) {
      return {
        persist: dirty ? this.persistedSnapshot() : undefined,
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "AppendEntriesResp",
            term: this.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
            conflictTerm: 0,
            conflictIndex: 1,
          },
        ],
        committedEntries: [],
      };
    }

    // Valid leader in current term
    this.role = "follower";
    this.inPreVote = false;
    this.preVotesGranted.clear();
    this.leaderId = msg.from;
    this.lastLeaderContactTick = this.tickCount;
    this.resetElectionTimer();

    // Handle stale AppendEntries whose prevLogIdx lies before our snapshotIndex
    if (msg.prevLogIdx < this.snapshotIndex) {
      const skip = this.snapshotIndex - msg.prevLogIdx;
      if (skip >= msg.entries.length) {
        // Entire RPC is already covered by our committed snapshot; do NOT advance
        // commitIndex past snapshotIndex since suffix entries after snapshotIndex
        // were not validated by this RPC (Raft Figure 2 AppendEntries Step 5).
        return {
          persist: dirty ? this.persistedSnapshot() : undefined,
          messages: [
            {
              protocolVersion: RPC_PROTOCOL_VERSION,
              type: "AppendEntriesResp",
              term: this.currentTerm,
              from: this.id,
              to: msg.from,
              success: true,
              matchIdx: this.snapshotIndex,
              conflictTerm: 0,
              conflictIndex: 1,
            },
          ],
          committedEntries: this.collectNewlyCommitted(),
        };
      }
      // Trim the entries already covered by snapshot and verify boundary term
      const boundaryTerm = msg.entries[skip - 1].term;
      if (boundaryTerm !== this.snapshotTerm) {
        return {
          persist: dirty ? this.persistedSnapshot() : undefined,
          messages: [
            {
              protocolVersion: RPC_PROTOCOL_VERSION,
              type: "AppendEntriesResp",
              term: this.currentTerm,
              from: this.id,
              to: msg.from,
              success: false,
              matchIdx: 0,
              conflictTerm: 0,
              conflictIndex: this.snapshotIndex + 1,
            },
          ],
          committedEntries: [],
        };
      }
      const trimmedEntries = msg.entries.slice(skip).map(cloneEntry);
      const nextLog = mergeLog(this.log, 0, trimmedEntries);
      if (nextLog !== this.log) {
        this.log = nextLog;
        this.recomputeConfigFromLog();
        dirty = true;
      }
      const newLogicalLen = this.lastLogIndex();
      const oldCommit = Math.min(this.commitIndex, newLogicalLen);
      const effectiveLeaderCommit = Math.min(msg.leaderCommit, msg.prevLogIdx + msg.entries.length);
      this.commitIndex = advanceFollowerCommit(oldCommit, effectiveLeaderCommit, newLogicalLen);
      return {
        persist: dirty ? this.persistedSnapshot() : undefined,
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "AppendEntriesResp",
            term: this.currentTerm,
            from: this.id,
            to: msg.from,
            success: true,
            matchIdx: this.snapshotIndex + trimmedEntries.length,
            conflictTerm: 0,
            conflictIndex: 1,
          },
        ],
        committedEntries: this.collectNewlyCommitted(),
      };
    }

    // Standard snapshot-aware prevLogMatches check (verified in `src/raft.ts`)
    const matches =
      this.snapshotIndex === 0
        ? canAcceptAppend(this.currentTerm, msg.term, this.log, msg.prevLogIdx, msg.prevLogTerm)
        : msg.term >= this.currentTerm &&
          snapPrevLogMatches(this.snapshotIndex, this.snapshotTerm, this.log, msg.prevLogIdx, msg.prevLogTerm);

    if (!matches) {
      const lastIdx = this.lastLogIndex();
      let conflictTerm = 0;
      let conflictIndex = Math.max(1, lastIdx + 1);
      if (msg.prevLogIdx <= lastIdx && msg.prevLogIdx > this.snapshotIndex) {
        conflictTerm = this.termAt(msg.prevLogIdx);
        let firstOfTerm = msg.prevLogIdx;
        while (firstOfTerm > this.snapshotIndex + 1 && this.termAt(firstOfTerm - 1) === conflictTerm) {
          firstOfTerm -= 1;
        }
        conflictIndex = Math.max(1, firstOfTerm);
      }
      return {
        persist: dirty ? this.persistedSnapshot() : undefined,
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "AppendEntriesResp",
            term: this.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
            conflictTerm,
            conflictIndex,
          },
        ],
        committedEntries: [],
      };
    }

    const localPrev = msg.prevLogIdx - this.snapshotIndex;
    const normalizedEntries = msg.entries.map(cloneEntry);
    const prevConflict = findFirstConflict(this.log, localPrev, normalizedEntries);
    if (prevConflict < normalizedEntries.length) {
      this.log = mergeLog(this.log, localPrev, normalizedEntries);
      this.recomputeConfigFromLog();
      dirty = true;
    }

    const newLogicalLen = this.lastLogIndex();
    const oldCommit = Math.min(this.commitIndex, newLogicalLen);
    // Raft Figure 2 AppendEntries Step 5: never advance commitIndex past the last
    // entry validated by this RPC (`prevLogIdx + entries.length`), while staying monotonic.
    const effectiveLeaderCommit = Math.min(msg.leaderCommit, msg.prevLogIdx + msg.entries.length);
    this.commitIndex = advanceFollowerCommit(oldCommit, effectiveLeaderCommit, newLogicalLen);

    return {
      persist: dirty ? this.persistedSnapshot() : undefined,
      messages: [
        {
          protocolVersion: RPC_PROTOCOL_VERSION,
          type: "AppendEntriesResp",
          term: this.currentTerm,
          from: this.id,
          to: msg.from,
          success: true,
          matchIdx: msg.prevLogIdx + msg.entries.length,
          conflictTerm: 0,
          conflictIndex: 1,
        },
      ],
      committedEntries: this.collectNewlyCommitted(),
    };
  }

  private handleAppendEntriesResp(msg: Extract<RaftMessage, { type: "AppendEntriesResp" }>): NodeReady {
    if (msg.term > this.currentTerm) {
      this.stepDown(msg.term);
      return { persist: this.persistedSnapshot(), messages: [], committedEntries: [] };
    }
    if (this.role !== "leader" || msg.term !== this.currentTerm) {
      return { messages: [], committedEntries: [] };
    }

    this.ensurePeerTracked(msg.from);
    this.peerContactTick.set(msg.from, this.tickCount);
    const messages: RaftMessage[] = [];
    let dirty = false;

    if (msg.success) {
      const prevMatch = this.matchIndex.get(msg.from) ?? 0;
      const nextMatch = Math.max(prevMatch, msg.matchIdx);
      this.matchIndex.set(msg.from, nextMatch);
      const curNext = this.nextIndex.get(msg.from) ?? 1;
      if (curNext < nextMatch + 1) {
        this.nextIndex.set(msg.from, nextMatch + 1);
      }
      const removedTarget = this.catchUpRemovedPeers.get(msg.from);
      if (removedTarget !== undefined && nextMatch >= removedTarget) {
        this.catchUpRemovedPeers.delete(msg.from);
      }
      if (this.autoAdvanceCommit) {
        dirty = this.advanceLeaderCommit(messages);
      }
      if (
        (this.nextIndex.get(msg.from) ?? 1) <= this.lastLogIndex() &&
        this.role === "leader" &&
        (this.isVotingMember(msg.from) || this.catchUpRemovedPeers.has(msg.from))
      ) {
        messages.push(this.buildReplicationMsg(msg.from));
      }
    } else {
      const curNext = this.nextIndex.get(msg.from) ?? 1;
      const minNext = (this.matchIndex.get(msg.from) ?? 0) + 1;
      const backed = Math.max(
        minNext,
        nextIndexOnReject(curNext, msg.conflictTerm, Math.max(1, msg.conflictIndex)),
      );
      if (backed < curNext) {
        this.nextIndex.set(msg.from, backed);
        messages.push(this.buildReplicationMsg(msg.from));
      }
    }

    return {
      persist: dirty ? this.persistedSnapshot() : undefined,
      messages,
      committedEntries: this.collectNewlyCommitted(),
    };
  }

  private handleInstallSnapshotReq(msg: Extract<RaftMessage, { type: "InstallSnapshotReq" }>): NodeReady {
    // Reject malformed, empty-membership, or duplicate-voter snapshots fail-closed
    // BEFORE mutating term, vote, role, leaderId, timers, or persisted state.
    if (!isValidClusterConfigShape(msg.config) || !isValidVotingConfig(msg.config)) {
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "InstallSnapshotResp",
            term: this.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
          },
        ],
        committedEntries: [],
      };
    }
    let dirty = false;
    if (msg.term > this.currentTerm) {
      this.stepDown(msg.term);
      dirty = true;
    }
    if (msg.term < this.currentTerm) {
      return {
        persist: dirty ? this.persistedSnapshot() : undefined,
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "InstallSnapshotResp",
            term: this.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
          },
        ],
        committedEntries: [],
      };
    }

    this.role = "follower";
    this.inPreVote = false;
    this.preVotesGranted.clear();
    this.leaderId = msg.from;
    this.lastLeaderContactTick = this.tickCount;
    this.resetElectionTimer();

    if (
      !canAcceptSnapshot(
        this.currentTerm,
        msg.term,
        this.snapshotIndex,
        this.commitIndex,
        msg.lastIncludedIndex,
        msg.config,
      )
    ) {
      return {
        persist: dirty ? this.persistedSnapshot() : undefined,
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "InstallSnapshotResp",
            term: this.currentTerm,
            from: this.id,
            to: msg.from,
            success: true,
            matchIdx: Math.max(this.snapshotIndex, this.commitIndex),
          },
        ],
        committedEntries: [],
      };
    }

    this.log = installSnapshotSuffix(
      this.snapshotIndex,
      this.log,
      msg.lastIncludedIndex,
      msg.lastIncludedTerm,
    );
    this.snapshotIndex = msg.lastIncludedIndex;
    this.snapshotTerm = msg.lastIncludedTerm;
    this.snapshotData = msg.data;
    this.snapshotConfig = cloneConfig(msg.config);
    this.commitIndex = Math.max(this.commitIndex, msg.lastIncludedIndex);
    this.lastApplied = Math.max(this.lastApplied, msg.lastIncludedIndex);
    this.recomputeConfigFromLog();
    dirty = true;

    return {
      persist: this.persistedSnapshot(),
      messages: [
        {
          protocolVersion: RPC_PROTOCOL_VERSION,
          type: "InstallSnapshotResp",
          term: this.currentTerm,
          from: this.id,
          to: msg.from,
          success: true,
          matchIdx: msg.lastIncludedIndex,
        },
      ],
      committedEntries: [],
      installedSnapshot: {
        index: msg.lastIncludedIndex,
        term: msg.lastIncludedTerm,
        data: msg.data,
        config: cloneConfig(msg.config),
      },
    };
  }

  private handleInstallSnapshotResp(msg: Extract<RaftMessage, { type: "InstallSnapshotResp" }>): NodeReady {
    if (msg.term > this.currentTerm) {
      this.stepDown(msg.term);
      return { persist: this.persistedSnapshot(), messages: [], committedEntries: [] };
    }
    if (this.role !== "leader" || msg.term !== this.currentTerm || !msg.success) {
      return { messages: [], committedEntries: [] };
    }
    this.ensurePeerTracked(msg.from);
    this.peerContactTick.set(msg.from, this.tickCount);
    const prevMatch = this.matchIndex.get(msg.from) ?? 0;
    const nextMatch = Math.max(prevMatch, msg.matchIdx);
    this.matchIndex.set(msg.from, nextMatch);
    const curNext = this.nextIndex.get(msg.from) ?? 1;
    if (curNext < nextMatch + 1) {
      this.nextIndex.set(msg.from, nextMatch + 1);
    }
    const removedTarget = this.catchUpRemovedPeers.get(msg.from);
    if (removedTarget !== undefined && nextMatch >= removedTarget) {
      this.catchUpRemovedPeers.delete(msg.from);
    }
    const messages: RaftMessage[] = [];
    const dirty = this.autoAdvanceCommit ? this.advanceLeaderCommit(messages) : false;
    if (
      (this.nextIndex.get(msg.from) ?? 1) <= this.lastLogIndex() &&
      this.role === "leader" &&
      (this.isVotingMember(msg.from) || this.catchUpRemovedPeers.has(msg.from))
    ) {
      messages.push(this.buildReplicationMsg(msg.from));
    }
    return {
      persist: dirty ? this.persistedSnapshot() : undefined,
      messages,
      committedEntries: this.collectNewlyCommitted(),
    };
  }
}
