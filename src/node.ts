/**
 * Real Sans-I/O `RaftNode` (etcd/raft-style state machine) with a verified
 * three-stage `DurabilityGate` (`DESIGN_VERIFICATION.md` §3.3):
 *
 *   Stage 1 (Pre-Transition Admission):
 *     Evaluates Raft consensus guards on confirmed `(durable, volatile)` while
 *     `gatePhase === "ready"`. Any durable mutation rolls `this` back to
 *     `preDurable`, latches `gatePhase = "awaiting_persist"`, and returns
 *     `{ persist, messages: [], committedEntries: [] }` (zero released effects).
 *     Transitions with unchanged durable state stay in `gatePhase = "ready"`
 *     and take Path 2A (Immediate Release).
 *
 *   Stage 2 (Post-Persistence Effect Release):
 *     - Path 2A (`durableEquals(pre, next)`): releases outbound RPCs immediately
 *       after verifying every acknowledgment against confirmed `durable`.
 *     - Path 2B (`!durableEquals(pre, next)`): after `storage.save(ready.persist)`,
 *       `confirmPersist()` atomically commits `durable`, updates `applyStatus`,
 *       verifies all deferred outbound RPCs against confirmed `durable` and their
 *       originating request via Dafny-verified authorization predicates, and
 *       returns the released messages. On persistence error, `failPersist()`
 *       latches `gatePhase = "halted"` with zero effects emitted.
 *
 *   Stage 3 (Sequential State-Machine Restoration & Application):
 *     - When `applyStatus === "restore_pending"` (`durable.snapshotIndex > lastApplied`),
 *       `pendingSnapshotRestore()` yields the snapshot; `nextEntryToApply()`,
 *       `compact()`, and `canReadLocalState()` are blocked until
 *       `confirmSnapshotRestored(snapshotIndex)` succeeds.
 *     - When `applyStatus === "synced"`, `nextEntryToApply()` + `confirmApplied(index)`
 *       advance `lastApplied` strictly one index at a time through `commitIndex`.
 *     - Any exception in `stateMachine.apply()` or `restore()` invokes `failApply()`,
 *       latching `gatePhase = "halted"` and blocking direct local reads until full
 *       recovery from `durable`.
 */

import {
  advanceFollowerCommit,
  appendEntriesSuffixMatchesDurable,
  canAcceptAppend,
  canAcceptSnapshot,
  canApplyNextEntry,
  canCompactUnderGate,
  canCompleteClientProposal,
  canConfirmPersist,
  canExposeLocalRead,
  canFailPersist,
  canGrantVote,
  canRestoreSnapshot,
  canSendAppendResponse,
  canSendInstallSnapshotResponse,
  canSendVoteResponse,
  canStartConfigChange,
  canStartTransition,
  compactLogSuffix,
  computeJointCommitIndex,
  deriveApplyStatus,
  findFirstConflict,
  hasValidMembers,
  installSnapshotSuffix,
  isJointQuorum,
  isLogUpToDate,
  isValidVotingConfig,
  lastConfigOffsetInPrefix,
  mergeLog,
  nextGatePhaseOnPropose,
  nextIndexOnReject,
  snapLastLogIndex,
  snapLastLogTerm,
  snapPrevLogMatches,
  snapTermAt,
  type ApplyStatus,
  type ClusterConfig,
  type DurableState,
  type EntryPayload,
  type GatePhase,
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
export type { ApplyStatus, DurableState, GatePhase };

export interface IndexedEntry {
  index: number;
  term: number;
  payload: EntryPayload;
}

export interface InstalledSnapshot {
  index: number;
  term: number;
  data: string;
  config: ClusterConfig;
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
  /** Present iff Stage 1 entered `awaiting_persist`; caller must save then invoke `confirmPersist()` or `failPersist()`. */
  persist?: PersistedState;
  /** Outbound RPCs authorized against confirmed `durable` (always empty while `persist !== undefined`). */
  messages: RaftMessage[];
  /** Always empty in Stage 1/2; Stage 3 drains sequential application via `nextEntryToApply()` + `confirmApplied()`. */
  committedEntries: IndexedEntry[];
  /** Present on `confirmPersist()` when a newly installed snapshot requires Stage 3 restoration. */
  installedSnapshot?: InstalledSnapshot;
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

type OriginatingEvidence =
  | { type: "none" }
  | { type: "rv" }
  | { type: "ae"; prevLogIdx: number; prevLogTerm: number; entries: LogEntry[] }
  | { type: "snap"; lastIncludedIndex: number; config: ClusterConfig };

interface Stage1Result {
  messages: RaftMessage[];
  evidence: OriginatingEvidence;
}

interface NodeStateSnapshot {
  durable: DurableState;
  role: Role;
  leaderId: string | null;
  commitIndex: number;
  lastApplied: number;
  applyStatus: ApplyStatus;
  config: ClusterConfig;
  lastConfigIndex: number;
  inPreVote: boolean;
  preVotesGranted: Set<string>;
  votesGranted: Set<string>;
  nextIndex: Map<string, number>;
  matchIndex: Map<string, number>;
  catchUpRemovedPeers: Map<string, number>;
  peerContactTick: Map<string, number>;
  tickCount: number;
  lastLeaderContactTick: number;
  quorumGraceUntilTick: number;
  electionElapsed: number;
  electionTimeout: number;
  heartbeatElapsed: number;
}

interface PendingTransition {
  nextSnap: NodeStateSnapshot;
  deferredMessages: RaftMessage[];
  evidence: OriginatingEvidence;
}

const EMPTY_CONFIG: ClusterConfig = { oldMembers: [], newMembers: [], inJoint: false };

function uniqueSorted(ids: string[]): string[] {
  return [...new Set(ids)].sort();
}

function emptyReady(): NodeReady {
  return { messages: [], committedEntries: [] };
}

function isNonNegInt(n: unknown): n is number {
  return typeof n === "number" && Number.isInteger(n) && n >= 0;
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

  // Confirmed durable state (replaced immutably; never mutated before confirmPersist())
  private durable: DurableState;

  // Three-stage DurabilityGate state
  private _gatePhase: GatePhase = "ready";
  private _applyStatus: ApplyStatus = "synced";
  private pending: PendingTransition | null = null;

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
    const initConfig: ClusterConfig = {
      oldMembers: initialMembers,
      newMembers: [...initialMembers],
      inJoint: false,
    };
    this.durable = {
      currentTerm: 0,
      votedFor: "",
      snapshotIndex: 0,
      snapshotTerm: 0,
      snapshotData: "",
      snapshotConfig: initConfig,
      log: [],
    };
    this.config = cloneConfig(initConfig);

    if (options.persisted) {
      const p = decodePersistedState(options.persisted);
      this.durable = {
        currentTerm: p.currentTerm,
        votedFor: p.votedFor,
        snapshotIndex: p.snapshotIndex,
        snapshotTerm: p.snapshotTerm,
        snapshotData: p.snapshotData,
        snapshotConfig: p.snapshotConfig,
        log: p.log,
      };
      this.commitIndex = p.snapshotIndex;
      // On startup from a persisted snapshot (snapshotIndex > 0), the in-memory
      // StateMachine has not restored snapshotData yet; enter `restore_pending`
      // until Stage 3 calls `confirmSnapshotRestored(snapshotIndex)`.
      this.lastApplied = 0;
      this._applyStatus = deriveApplyStatus(this.durable.snapshotIndex, this.lastApplied);
      this.recomputeConfigFromLog();
    }

    this.resetElectionTimer();
  }

  // ── Read-only views of confirmed durable & gate state ──────

  get currentTerm(): number {
    return this.durable.currentTerm;
  }

  get votedFor(): string {
    return this.durable.votedFor;
  }

  get snapshotIndex(): number {
    return this.durable.snapshotIndex;
  }

  get snapshotTerm(): number {
    return this.durable.snapshotTerm;
  }

  get snapshotData(): string {
    return this.durable.snapshotData;
  }

  get snapshotConfig(): ClusterConfig {
    return this.durable.snapshotConfig;
  }

  get log(): LogEntry[] {
    return this.durable.log;
  }

  get gatePhase(): GatePhase {
    return this._gatePhase;
  }

  get applyStatus(): ApplyStatus {
    return this._applyStatus;
  }

  durableState(): DurableState {
    return {
      currentTerm: this.durable.currentTerm,
      votedFor: this.durable.votedFor,
      snapshotIndex: this.durable.snapshotIndex,
      snapshotTerm: this.durable.snapshotTerm,
      snapshotData: this.durable.snapshotData,
      snapshotConfig: cloneConfig(this.durable.snapshotConfig),
      log: this.durable.log.map(cloneEntry),
    };
  }

  private setDurable(patch: Partial<DurableState>): void {
    this.durable = { ...this.durable, ...patch };
  }

  private toPersistedState(d: DurableState): PersistedState {
    return clonePersistedState({
      formatVersion: WAL_FORMAT_VERSION,
      currentTerm: d.currentTerm,
      votedFor: d.votedFor,
      snapshotIndex: d.snapshotIndex,
      snapshotTerm: d.snapshotTerm,
      snapshotData: d.snapshotData,
      snapshotConfig: d.snapshotConfig,
      log: d.log.map(cloneEntry),
    });
  }

  private captureSnapshot(): NodeStateSnapshot {
    return {
      durable: this.durable,
      role: this.role,
      leaderId: this.leaderId,
      commitIndex: this.commitIndex,
      lastApplied: this.lastApplied,
      applyStatus: this._applyStatus,
      config: cloneConfig(this.config),
      lastConfigIndex: this.lastConfigIndex,
      inPreVote: this.inPreVote,
      preVotesGranted: new Set(this.preVotesGranted),
      votesGranted: new Set(this.votesGranted),
      nextIndex: new Map(this.nextIndex),
      matchIndex: new Map(this.matchIndex),
      catchUpRemovedPeers: new Map(this.catchUpRemovedPeers),
      peerContactTick: new Map(this.peerContactTick),
      tickCount: this.tickCount,
      lastLeaderContactTick: this.lastLeaderContactTick,
      quorumGraceUntilTick: this.quorumGraceUntilTick,
      electionElapsed: this.electionElapsed,
      electionTimeout: this.electionTimeout,
      heartbeatElapsed: this.heartbeatElapsed,
    };
  }

  private restoreSnapshot(snap: NodeStateSnapshot): void {
    this.durable = snap.durable;
    this.role = snap.role;
    this.leaderId = snap.leaderId;
    this.commitIndex = snap.commitIndex;
    this.lastApplied = snap.lastApplied;
    this._applyStatus = snap.applyStatus;
    this.config = cloneConfig(snap.config);
    this.lastConfigIndex = snap.lastConfigIndex;
    this.inPreVote = snap.inPreVote;
    this.preVotesGranted = new Set(snap.preVotesGranted);
    this.votesGranted = new Set(snap.votesGranted);
    this.nextIndex = new Map(snap.nextIndex);
    this.matchIndex = new Map(snap.matchIndex);
    this.catchUpRemovedPeers = new Map(snap.catchUpRemovedPeers);
    this.peerContactTick = new Map(snap.peerContactTick);
    this.tickCount = snap.tickCount;
    this.lastLeaderContactTick = snap.lastLeaderContactTick;
    this.quorumGraceUntilTick = snap.quorumGraceUntilTick;
    this.electionElapsed = snap.electionElapsed;
    this.electionTimeout = snap.electionTimeout;
    this.heartbeatElapsed = snap.heartbeatElapsed;
  }

  private authorizeOutboundMessages(messages: RaftMessage[], evidence: OriginatingEvidence): RaftMessage[] {
    if (this._gatePhase !== "ready") {
      throw new Error(`DurabilityGate violation: attempted to authorize outbound messages while ${this._gatePhase}`);
    }
    for (const m of messages) {
      switch (m.type) {
        case "RequestVoteResp": {
          if (!canSendVoteResponse(this._gatePhase, this.durable, m.term, m.to, m.granted)) {
            throw new Error(
              `DurabilityGate violation: unauthorized RequestVoteResp(term=${m.term}, to=${m.to}, granted=${m.granted})`,
            );
          }
          break;
        }
        case "AppendEntriesResp": {
          if (evidence.type !== "ae") {
            throw new Error("DurabilityGate violation: AppendEntriesResp missing originating AppendEntriesReq");
          }
          if (
            !canSendAppendResponse(
              this._gatePhase,
              this.durable,
              evidence.prevLogIdx,
              evidence.prevLogTerm,
              evidence.entries,
              m.term,
              m.success,
              m.matchIdx,
            )
          ) {
            throw new Error(
              `DurabilityGate violation: unauthorized AppendEntriesResp(term=${m.term}, success=${m.success}, matchIdx=${m.matchIdx})`,
            );
          }
          break;
        }
        case "InstallSnapshotResp": {
          if (evidence.type !== "snap") {
            throw new Error("DurabilityGate violation: InstallSnapshotResp missing originating InstallSnapshotReq");
          }
          if (
            !canSendInstallSnapshotResponse(
              this._gatePhase,
              this.durable,
              this.commitIndex,
              evidence.lastIncludedIndex,
              evidence.config,
              m.term,
              m.success,
              m.matchIdx,
            )
          ) {
            throw new Error(
              `DurabilityGate violation: unauthorized InstallSnapshotResp(term=${m.term}, success=${m.success}, matchIdx=${m.matchIdx})`,
            );
          }
          break;
        }
        case "RequestVoteReq":
        case "AppendEntriesReq":
        case "InstallSnapshotReq": {
          if (m.term !== this.durable.currentTerm) {
            throw new Error(
              `DurabilityGate violation: outbound ${m.type} term ${m.term} !== durable.currentTerm ${this.durable.currentTerm}`,
            );
          }
          break;
        }
        case "PreVoteReq":
        case "PreVoteResp":
          break;
      }
    }
    return messages;
  }

  private runStage1(fn: () => Stage1Result): NodeReady {
    if (!canStartTransition(this._gatePhase)) {
      return emptyReady();
    }
    const preSnap = this.captureSnapshot();
    try {
      const result = fn();

      // Verified Stage 1 -> Stage 2 branch: identical immutable reference short-circuits
      // only on large logs (>512 entries); otherwise execute `nextGatePhaseOnPropose` directly.
      const nextPhase: GatePhase =
        preSnap.durable === this.durable && this.durable.log.length > 512
          ? "ready"
          : nextGatePhaseOnPropose(this._gatePhase, preSnap.durable, this.durable);

      if (nextPhase === "ready") {
        // Path 2A — Immediate Release (no durable state mutation)
        this._applyStatus = deriveApplyStatus(this.durable.snapshotIndex, this.lastApplied);
        const messages = this.authorizeOutboundMessages(result.messages, result.evidence);
        return { messages, committedEntries: [] };
      }

      // Path 2B — Persisted Release: prepare persisted payload BEFORE arming pending state
      // so a throwing serialization cannot leave a releasable pending transition behind.
      const nextSnap = this.captureSnapshot();
      const persist = this.toPersistedState(nextSnap.durable);
      this.restoreSnapshot(preSnap);
      this.pending = {
        nextSnap,
        deferredMessages: result.messages,
        evidence: result.evidence,
      };
      this._gatePhase = nextPhase; // "awaiting_persist"
      return {
        persist,
        messages: [],
        committedEntries: [],
      };
    } catch (err) {
      // Option A (fail-closed): latch halted and clear pending before attempting
      // rollback so the halt survives even if `restoreSnapshot` itself throws.
      this.pending = null;
      this._gatePhase = "halted";
      try {
        this.restoreSnapshot(preSnap);
      } catch {
        // Preserve halted state and rethrow the original transition exception.
      }
      this.pending = null;
      this._gatePhase = "halted";
      throw err;
    }
  }

  // ── Public Stage 2B & Stage 3 DurabilityGate API ───────────

  /**
   * Stage 2B success transition: call ONLY AFTER `storage.save(ready.persist)`
   * has durably resolved. Atomically installs the pending durable state,
   * updates `applyStatus`, authorizes deferred outbound RPCs against confirmed
   * `durable`, and returns the released `NodeReady`.
   *
   * If deferred authorization throws after successful persistence, retains the
   * newly confirmed durable state (matching storage), clears pending state,
   * latches `gatePhase = "halted"`, and rethrows.
   */
  confirmPersist(): NodeReady {
    if (!canConfirmPersist(this._gatePhase) || this.pending === null) {
      return emptyReady();
    }
    const prevSnapshotIndex = this.durable.snapshotIndex;
    const { nextSnap, deferredMessages, evidence } = this.pending;
    this.pending = null;
    try {
      this.restoreSnapshot(nextSnap);
      this._applyStatus = deriveApplyStatus(this.durable.snapshotIndex, this.lastApplied);
      this._gatePhase = "ready";
      const messages = this.authorizeOutboundMessages(deferredMessages, evidence);
      const snapshotNeedsRestore =
        this.durable.snapshotIndex > prevSnapshotIndex ? this.pendingSnapshotRestore() : null;
      return {
        messages,
        committedEntries: [],
        installedSnapshot: snapshotNeedsRestore ?? undefined,
      };
    } catch (err) {
      // Storage has already persisted `nextSnap.durable`: retain confirmed durable
      // state so memory never disagrees with storage, clear pending, latch halted.
      this.pending = null;
      this._gatePhase = "halted";
      throw err;
    }
  }

  /**
   * Stage 2B persistence failure latch: drops pending state, leaves confirmed
   * `durable` untouched, and latches `gatePhase = "halted"` (zero effects until recovery).
   */
  failPersist(): void {
    if (!canFailPersist(this._gatePhase)) return;
    this.pending = null;
    this._gatePhase = "halted";
  }

  /**
   * Stage 3 fail-closed application failure latch: invoked whenever
   * `stateMachine.apply()` or `stateMachine.restore()` throws. Latches
   * `gatePhase = "halted"` so no further effects or dirty local reads occur
   * until full state-machine reconstruction from `durable`.
   */
  failApply(): void {
    this.pending = null;
    this._gatePhase = "halted";
  }

  /**
   * Returns true iff direct local reads of the attached `StateMachine` are
   * authorized (`gatePhase !== "halted" && applyStatus === "synced"`).
   */
  canReadLocalState(): boolean {
    return canExposeLocalRead(this._gatePhase, this._applyStatus);
  }

  /**
   * Stage 3A: returns the confirmed durable snapshot awaiting restoration when
   * `gatePhase === "ready" && applyStatus === "restore_pending"`, or `null`.
   */
  pendingSnapshotRestore(): InstalledSnapshot | null {
    if (
      !canRestoreSnapshot(
        this._gatePhase,
        this._applyStatus,
        this.durable.snapshotIndex,
        this.lastApplied,
        this.durable.snapshotIndex,
      )
    ) {
      return null;
    }
    return {
      index: this.durable.snapshotIndex,
      term: this.durable.snapshotTerm,
      data: this.durable.snapshotData,
      config: cloneConfig(this.durable.snapshotConfig),
    };
  }

  /**
   * Stage 3A completion: call after `stateMachine.restore(snap.data)` succeeds.
   * Advances `lastApplied = index` and transitions `applyStatus` to `"synced"`.
   */
  confirmSnapshotRestored(index: number): boolean {
    if (
      !isNonNegInt(index) ||
      !canRestoreSnapshot(this._gatePhase, this._applyStatus, this.durable.snapshotIndex, this.lastApplied, index)
    ) {
      return false;
    }
    this.lastApplied = index;
    this._applyStatus = deriveApplyStatus(this.durable.snapshotIndex, this.lastApplied);
    return true;
  }

  /**
   * Stage 3B: returns the next committed entry to apply at `lastApplied + 1`
   * iff `gatePhase === "ready" && applyStatus === "synced" && lastApplied < commitIndex`.
   */
  nextEntryToApply(): IndexedEntry | null {
    const nextIdx = this.lastApplied + 1;
    if (
      !canApplyNextEntry(
        this._gatePhase,
        this._applyStatus,
        this.durable.snapshotIndex,
        this.commitIndex,
        this.lastApplied,
        nextIdx,
      )
    ) {
      return null;
    }
    const offset = nextIdx - this.durable.snapshotIndex - 1;
    if (offset < 0 || offset >= this.durable.log.length) return null;
    const entry = this.durable.log[offset];
    return {
      index: nextIdx,
      term: entry.term,
      payload: clonePayload(entry.payload),
    };
  }

  /**
   * Stage 3B client proposal check: true iff `(proposalIndex, proposalTerm, proposalCommand)`
   * matches the current `nextEntryToApply()` under the verified `canCompleteClientProposal` guard.
   */
  canCompleteProposal(proposalIndex: number, proposalTerm: number, proposalCommand: string): boolean {
    if (!isNonNegInt(proposalIndex) || !isNonNegInt(proposalTerm)) return false;
    const next = this.nextEntryToApply();
    if (!next) return false;
    return canCompleteClientProposal(
      this._gatePhase,
      this._applyStatus,
      this.durable.snapshotIndex,
      this.commitIndex,
      this.lastApplied,
      proposalIndex,
      proposalTerm,
      proposalCommand,
      { term: next.term, payload: next.payload },
    );
  }

  /**
   * Stage 3B completion: call after processing `nextEntryToApply()`. Advances
   * `lastApplied` strictly by `+1` up to `commitIndex`.
   */
  confirmApplied(index: number): boolean {
    if (
      !isNonNegInt(index) ||
      !canApplyNextEntry(
        this._gatePhase,
        this._applyStatus,
        this.durable.snapshotIndex,
        this.commitIndex,
        this.lastApplied,
        index,
      )
    ) {
      return false;
    }
    this.lastApplied = index;
    return true;
  }

  // ── Internal Raft helpers ──────────────────────────────────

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
    const offset = lastConfigOffsetInPrefix(this.durable.log, this.durable.log.length);
    if (offset >= 0) {
      const cfg = configFromPayload(this.durable.log[offset].payload);
      if (cfg) {
        this.config = cfg;
        this.lastConfigIndex = this.durable.snapshotIndex + offset + 1;
        return;
      }
    }
    this.config = cloneConfig(this.durable.snapshotConfig);
    this.lastConfigIndex = this.durable.snapshotIndex;
  }

  lastLogIndex(): number {
    return snapLastLogIndex(this.durable.snapshotIndex, this.durable.log);
  }

  lastLogTerm(): number {
    return snapLastLogTerm(this.durable.snapshotIndex, this.durable.snapshotTerm, this.durable.log);
  }

  termAt(logicalIndex: number): number {
    return snapTermAt(this.durable.snapshotIndex, this.durable.snapshotTerm, this.durable.log, logicalIndex);
  }

  persistedSnapshot(): PersistedState {
    return this.toPersistedState(this.durable);
  }

  private stepDown(newTerm: number): void {
    this.setDurable({ currentTerm: newTerm, votedFor: "" });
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

  private initLeaderState(): void {
    this.role = "leader";
    this.leaderId = this.id;
    this.heartbeatElapsed = 0;
    this.lastLeaderContactTick = -1;
    this.catchUpRemovedPeers.clear();
    this.peerContactTick.clear();
    const prevLastIdx = this.lastLogIndex();
    if (this.appendNoOpOnElection) {
      // Raft §8: commit a current-term no-op on election so prior-term entries become visible after restart.
      this.setDurable({ log: [...this.durable.log, noopEntry(this.durable.currentTerm)] });
    }
    const lastIdx = this.lastLogIndex();
    this.nextIndex.clear();
    this.matchIndex.clear();
    for (const member of this.allConfigMembers()) {
      this.nextIndex.set(member, member === this.id ? lastIdx + 1 : prevLastIdx + 1);
      this.matchIndex.set(member, member === this.id ? lastIdx : 0);
    }
    for (const voter of this.votesGranted) {
      this.peerContactTick.set(voter, this.tickCount);
    }
    this.peerContactTick.set(this.id, this.tickCount);
    this.quorumGraceUntilTick = this.tickCount + this.quorumCheckWindow();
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
    if (nextIdx <= this.durable.snapshotIndex) {
      return {
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: "InstallSnapshotReq",
        term: this.durable.currentTerm,
        from: this.id,
        to: peer,
        lastIncludedIndex: this.durable.snapshotIndex,
        lastIncludedTerm: this.durable.snapshotTerm,
        data: this.durable.snapshotData,
        config: cloneConfig(this.durable.snapshotConfig),
      };
    }
    const prevLogIdx = nextIdx - 1;
    const prevLogTerm = this.termAt(prevLogIdx);
    const sliceStart = prevLogIdx - this.durable.snapshotIndex;
    const entries = this.durable.log.slice(sliceStart).map(cloneEntry);
    return {
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "AppendEntriesReq",
      term: this.durable.currentTerm,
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

  private advanceLeaderCommit(messages: RaftMessage[]): void {
    if (this.role !== "leader" || !isValidVotingConfig(this.config)) return;
    this.matchIndex.set(this.id, this.lastLogIndex());

    const relOldMatches = this.config.oldMembers.map(m =>
      Math.max(0, (this.matchIndex.get(m) ?? 0) - this.durable.snapshotIndex),
    );
    const relNewMatches = this.config.inJoint
      ? this.config.newMembers.map(m =>
          Math.max(0, (this.matchIndex.get(m) ?? 0) - this.durable.snapshotIndex),
        )
      : relOldMatches;
    const newSize = this.config.inJoint ? this.config.newMembers.length : this.config.oldMembers.length;
    const relCommit = Math.max(0, this.commitIndex - this.durable.snapshotIndex);

    const nextRel = computeJointCommitIndex(
      this.durable.log,
      relOldMatches,
      this.config.oldMembers.length,
      relNewMatches,
      newSize,
      this.config.inJoint,
      this.durable.currentTerm,
      relCommit,
    );
    const nextCommit = this.durable.snapshotIndex + nextRel;
    if (nextCommit > this.commitIndex) {
      this.commitIndex = nextCommit;
      // Raft §6: Once C_old,new commits, leader automatically appends C_new.
      if (this.config.inJoint && this.commitIndex >= this.lastConfigIndex) {
        const prevMembers = uniqueSorted([...this.config.oldMembers, ...this.config.newMembers]);
        const finalCfg: ClusterConfig = {
          oldMembers: [...this.config.newMembers],
          newMembers: [...this.config.newMembers],
          inJoint: false,
        };
        this.setDurable({ log: [...this.durable.log, configEntry(this.durable.currentTerm, finalCfg)] });
        this.recomputeConfigFromLog();
        const cNewIndex = this.lastLogIndex();
        this.matchIndex.set(this.id, cNewIndex);
        for (const m of this.allConfigMembers()) this.ensurePeerTracked(m);
        for (const prev of prevMembers) {
          if (prev !== this.id && !this.isVotingMember(prev)) {
            this.catchUpRemovedPeers.set(prev, cNewIndex);
            this.ensurePeerTracked(prev);
          }
        }
        if (this.config.oldMembers.length === 1 && this.isVotingMember(this.id)) {
          this.advanceLeaderCommit(messages);
          return;
        }
      } else if (!this.config.inJoint && this.commitIndex >= this.lastConfigIndex && !this.isVotingMember(this.id)) {
        messages.push(...this.broadcastAppendEntries());
        this.stepDownToFollower();
        return;
      }
      messages.push(...this.broadcastAppendEntries());
    }
  }

  private startPreVoteInner(): Stage1Result {
    if (!this.isVotingMember(this.id)) {
      return { messages: [], evidence: { type: "none" } };
    }
    this.role = "follower";
    this.leaderId = null;
    this.inPreVote = true;
    this.preVotesGranted = new Set([this.id]);
    this.resetElectionTimer();

    if (this.hasPreVoteQuorum()) {
      this.inPreVote = false;
      this.preVotesGranted.clear();
      return this.startElectionInner();
    }

    const nextTerm = this.durable.currentTerm + 1;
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
    return { messages, evidence: { type: "none" } };
  }

  private startElectionInner(): Stage1Result {
    if (!this.isVotingMember(this.id)) {
      return { messages: [], evidence: { type: "none" } };
    }
    this.inPreVote = false;
    this.preVotesGranted.clear();
    this.setDurable({ currentTerm: this.durable.currentTerm + 1, votedFor: this.id });
    this.role = "candidate";
    this.leaderId = null;
    this.votesGranted = new Set([this.id]);
    this.resetElectionTimer();

    const messages: RaftMessage[] = [];
    if (this.hasVoteQuorum()) {
      this.initLeaderState();
      messages.push(...this.broadcastAppendEntries());
      if (this.autoAdvanceCommit) {
        this.advanceLeaderCommit(messages);
      }
      return { messages, evidence: { type: "none" } };
    }

    const lastIdx = this.lastLogIndex();
    const lastTerm = this.lastLogTerm();
    for (const peer of this.allConfigMembers()) {
      if (peer === this.id) continue;
      messages.push({
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: "RequestVoteReq",
        term: this.durable.currentTerm,
        from: this.id,
        to: peer,
        lastLogIdx: lastIdx,
        lastLogTerm: lastTerm,
      });
    }
    return { messages, evidence: { type: "none" } };
  }

  // ── Public Stage 1 API: Logical Tick & Elections ───────────

  tick(): NodeReady {
    return this.runStage1(() => {
      this.tickCount += 1;
      if (this.role === "leader") {
        const checkWindow = this.quorumCheckWindow();
        if (this.tickCount >= this.quorumGraceUntilTick && !this.hasQuorumContact(checkWindow)) {
          this.stepDownToFollower();
          return { messages: [], evidence: { type: "none" } };
        }
        this.heartbeatElapsed += 1;
        if (this.heartbeatElapsed >= this.heartbeatInterval) {
          this.heartbeatElapsed = 0;
          return { messages: this.broadcastAppendEntries(), evidence: { type: "none" } };
        }
        return { messages: [], evidence: { type: "none" } };
      }

      if (!this.isVotingMember(this.id)) {
        return { messages: [], evidence: { type: "none" } };
      }

      this.electionElapsed += 1;
      if (this.electionElapsed >= this.electionTimeout) {
        return this.preVote ? this.startPreVoteInner() : this.startElectionInner();
      }
      return { messages: [], evidence: { type: "none" } };
    });
  }

  startPreVote(): NodeReady {
    return this.runStage1(() => this.startPreVoteInner());
  }

  startElection(): NodeReady {
    return this.runStage1(() => this.startElectionInner());
  }

  /** Explicitly run leader commit advancement (useful when `autoAdvanceCommit: false`). */
  advanceCommit(): NodeReady {
    return this.runStage1(() => {
      const messages: RaftMessage[] = [];
      this.advanceLeaderCommit(messages);
      return { messages, evidence: { type: "none" } };
    });
  }

  /**
   * Sans-I/O Stage 1 helper: emit a single `nextIndex`-driven replication RPC
   * (`InstallSnapshotReq` or `AppendEntriesReq`) to `peer` if this node is a
   * ready leader tracking `peer`. Leaves logical tick counters untouched.
   */
  replicateTo(peer: string): NodeReady {
    return this.runStage1(() => {
      if (
        this.role !== "leader" ||
        peer === this.id ||
        (!this.isVotingMember(peer) && !this.catchUpRemovedPeers.has(peer))
      ) {
        return { messages: [], evidence: { type: "none" } };
      }
      return { messages: [this.buildReplicationMsg(peer)], evidence: { type: "none" } };
    });
  }

  // ── Public Stage 1 API: Client Command Proposal ────────────

  propose(command: string): {
    ok: boolean;
    index?: number;
    term?: number;
    leaderId: string | null;
    ready: NodeReady;
  } {
    if (!canStartTransition(this._gatePhase)) {
      return { ok: false, leaderId: null, ready: emptyReady() };
    }
    if (this.role !== "leader") {
      return { ok: false, leaderId: this.leaderId, ready: emptyReady() };
    }
    let proposedIndex: number | undefined;
    let proposedTerm: number | undefined;
    const ready = this.runStage1(() => {
      this.setDurable({ log: [...this.durable.log, commandEntry(this.durable.currentTerm, command)] });
      proposedIndex = this.lastLogIndex();
      proposedTerm = this.durable.currentTerm;
      this.matchIndex.set(this.id, proposedIndex);
      const messages = this.broadcastAppendEntries();
      if (this.autoAdvanceCommit) {
        this.advanceLeaderCommit(messages);
      }
      return { messages, evidence: { type: "none" } };
    });
    return {
      ok: true,
      index: proposedIndex,
      term: proposedTerm,
      leaderId: this.id,
      ready,
    };
  }

  // ── Public Stage 1 API: Joint-Consensus Membership Change ──

  proposeConfigChange(newMembers: string[]): { ok: boolean; reason?: string; ready: NodeReady } {
    if (!canStartTransition(this._gatePhase)) {
      return {
        ok: false,
        reason: `Node is not ready (gatePhase=${this._gatePhase})`,
        ready: emptyReady(),
      };
    }
    if (!isStringArray(newMembers) || !hasValidMembers(newMembers)) {
      return {
        ok: false,
        reason: "Cluster membership must be non-empty with distinct non-blank member IDs",
        ready: emptyReady(),
      };
    }
    const clean = [...newMembers].sort();
    if (!canStartConfigChange(this.role === "leader", this.config.inJoint, this.commitIndex, this.lastConfigIndex)) {
      return {
        ok: false,
        reason: "Cannot start config change (not leader, already in joint config, or previous config uncommitted)",
        ready: emptyReady(),
      };
    }
    const ready = this.runStage1(() => {
      const jointCfg: ClusterConfig = {
        oldMembers: [...this.config.oldMembers],
        newMembers: clean,
        inJoint: true,
      };
      this.setDurable({ log: [...this.durable.log, configEntry(this.durable.currentTerm, jointCfg)] });
      this.recomputeConfigFromLog();
      this.matchIndex.set(this.id, this.lastLogIndex());
      for (const m of this.allConfigMembers()) this.ensurePeerTracked(m);
      this.quorumGraceUntilTick = Math.max(this.quorumGraceUntilTick, this.tickCount + this.quorumCheckWindow());
      const messages = this.broadcastAppendEntries();
      if (this.autoAdvanceCommit) {
        this.advanceLeaderCommit(messages);
      }
      return { messages, evidence: { type: "none" } };
    });
    return { ok: true, ready };
  }

  // ── Public Stage 1 API: Local Log Compaction / Snapshot ────

  compact(
    compactTo: number,
    snapshotData: string,
    snapshotAppliedIndex: number,
  ): { ok: boolean; ready: NodeReady } {
    if (
      !Number.isInteger(compactTo) ||
      !isNonNegInt(snapshotAppliedIndex) ||
      !canCompactUnderGate(
        this._gatePhase,
        this._applyStatus,
        this.durable,
        this.commitIndex,
        this.lastApplied,
        snapshotAppliedIndex,
        compactTo,
      )
    ) {
      return { ok: false, ready: emptyReady() };
    }
    const ready = this.runStage1(() => {
      const newSnapTerm = snapTermAt(
        this.durable.snapshotIndex,
        this.durable.snapshotTerm,
        this.durable.log,
        compactTo,
      );
      const count = compactTo - this.durable.snapshotIndex;
      const cfgOffset = lastConfigOffsetInPrefix(this.durable.log, count);
      const cfg =
        cfgOffset >= 0
          ? configFromPayload(this.durable.log[cfgOffset].payload)!
          : cloneConfig(this.durable.snapshotConfig);
      this.setDurable({
        log: compactLogSuffix(this.durable.snapshotIndex, this.durable.log, compactTo),
        snapshotIndex: compactTo,
        snapshotTerm: newSnapTerm,
        snapshotData,
        snapshotConfig: cfg,
      });
      this.recomputeConfigFromLog();
      return { messages: [], evidence: { type: "none" } };
    });
    return { ok: true, ready };
  }

  // ── Public Stage 1 API: Inbound RPC Handler ────────────────

  stepMessage(msg: RaftMessage): NodeReady {
    return this.runStage1(() => {
      if (msg.protocolVersion !== RPC_PROTOCOL_VERSION) {
        if (msg.type === "AppendEntriesReq") {
          return {
            messages: [
              {
                protocolVersion: RPC_PROTOCOL_VERSION,
                type: "AppendEntriesResp",
                term: this.durable.currentTerm,
                from: this.id,
                to: msg.from,
                success: false,
                matchIdx: 0,
                conflictTerm: 0,
                conflictIndex: Math.max(1, this.lastLogIndex() + 1),
              },
            ],
            evidence: { type: "ae", prevLogIdx: 0, prevLogTerm: 0, entries: [] },
          };
        }
        if (msg.type === "InstallSnapshotReq") {
          return {
            messages: [
              {
                protocolVersion: RPC_PROTOCOL_VERSION,
                type: "InstallSnapshotResp",
                term: this.durable.currentTerm,
                from: this.id,
                to: msg.from,
                success: false,
                matchIdx: 0,
              },
            ],
            evidence: { type: "snap", lastIncludedIndex: 0, config: EMPTY_CONFIG },
          };
        }
        if (msg.type === "RequestVoteReq") {
          return {
            messages: [
              {
                protocolVersion: RPC_PROTOCOL_VERSION,
                type: "RequestVoteResp",
                term: this.durable.currentTerm,
                from: this.id,
                to: msg.from,
                granted: false,
              },
            ],
            evidence: { type: "rv" },
          };
        }
        if (msg.type === "PreVoteReq") {
          return {
            messages: [
              {
                protocolVersion: RPC_PROTOCOL_VERSION,
                type: "PreVoteResp",
                term: this.durable.currentTerm,
                from: this.id,
                to: msg.from,
                granted: false,
              },
            ],
            evidence: { type: "none" },
          };
        }
        return { messages: [], evidence: { type: "none" } };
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
    });
  }

  private handlePreVoteReq(msg: Extract<RaftMessage, { type: "PreVoteReq" }>): Stage1Result {
    if (!isNonNegInt(msg.term) || !isNonNegInt(msg.lastLogIdx) || !isNonNegInt(msg.lastLogTerm)) {
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "PreVoteResp",
            term: this.durable.currentTerm,
            from: this.id,
            to: msg.from,
            granted: false,
          },
        ],
        evidence: { type: "none" },
      };
    }
    const upToDate = isLogUpToDate(
      msg.lastLogTerm,
      msg.lastLogIdx,
      this.lastLogTerm(),
      this.lastLogIndex(),
    );
    const termAllows =
      msg.term > this.durable.currentTerm ||
      (msg.term === this.durable.currentTerm && (this.durable.votedFor === "" || this.durable.votedFor === msg.from));
    const grant = !this.hasActiveLeaderLease() && termAllows && upToDate;
    return {
      messages: [
        {
          protocolVersion: RPC_PROTOCOL_VERSION,
          type: "PreVoteResp",
          term: grant ? msg.term : this.durable.currentTerm,
          from: this.id,
          to: msg.from,
          granted: grant,
        },
      ],
      evidence: { type: "none" },
    };
  }

  private handlePreVoteResp(msg: Extract<RaftMessage, { type: "PreVoteResp" }>): Stage1Result {
    if (!this.inPreVote || this.role !== "follower" || !isNonNegInt(msg.term)) {
      return { messages: [], evidence: { type: "none" } };
    }
    if (!msg.granted) {
      if (msg.term > this.durable.currentTerm && !this.hasActiveLeaderLease() && this.isVotingMember(msg.from)) {
        this.stepDown(msg.term);
      }
      return { messages: [], evidence: { type: "none" } };
    }
    if (msg.term === this.durable.currentTerm + 1) {
      this.preVotesGranted.add(msg.from);
      if (this.hasPreVoteQuorum()) {
        this.inPreVote = false;
        this.preVotesGranted.clear();
        return this.startElectionInner();
      }
    }
    return { messages: [], evidence: { type: "none" } };
  }

  private handleRequestVoteReq(msg: Extract<RaftMessage, { type: "RequestVoteReq" }>): Stage1Result {
    if (
      !isNonNegInt(msg.term) ||
      !isNonNegInt(msg.lastLogIdx) ||
      !isNonNegInt(msg.lastLogTerm) ||
      this.hasActiveLeaderLease()
    ) {
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "RequestVoteResp",
            term: this.durable.currentTerm,
            from: this.id,
            to: msg.from,
            granted: false,
          },
        ],
        evidence: { type: "rv" },
      };
    }

    const upToDate = isLogUpToDate(
      msg.lastLogTerm,
      msg.lastLogIdx,
      this.lastLogTerm(),
      this.lastLogIndex(),
    );
    const grant =
      this.durable.snapshotIndex === 0
        ? canGrantVote(
            this.durable.currentTerm,
            this.durable.votedFor,
            this.durable.log,
            msg.term,
            msg.from,
            msg.lastLogIdx,
            msg.lastLogTerm,
          )
        : msg.term >= this.durable.currentTerm &&
          (msg.term > this.durable.currentTerm || this.durable.votedFor === "" || this.durable.votedFor === msg.from) &&
          upToDate;

    if (msg.term > this.durable.currentTerm) {
      this.stepDown(msg.term);
    }
    if (grant) {
      this.role = "follower";
      this.inPreVote = false;
      this.preVotesGranted.clear();
      if (this.durable.votedFor !== msg.from) {
        this.setDurable({ votedFor: msg.from });
      }
      this.resetElectionTimer();
    }

    return {
      messages: [
        {
          protocolVersion: RPC_PROTOCOL_VERSION,
          type: "RequestVoteResp",
          term: this.durable.currentTerm,
          from: this.id,
          to: msg.from,
          granted: grant,
        },
      ],
      evidence: { type: "rv" },
    };
  }

  private handleRequestVoteResp(msg: Extract<RaftMessage, { type: "RequestVoteResp" }>): Stage1Result {
    if (!isNonNegInt(msg.term)) return { messages: [], evidence: { type: "none" } };
    if (msg.term > this.durable.currentTerm) {
      this.stepDown(msg.term);
      return { messages: [], evidence: { type: "none" } };
    }
    if (this.role === "candidate" && msg.term === this.durable.currentTerm && msg.granted) {
      this.votesGranted.add(msg.from);
      if (this.hasVoteQuorum()) {
        this.initLeaderState();
        const messages = this.broadcastAppendEntries();
        if (this.autoAdvanceCommit) {
          this.advanceLeaderCommit(messages);
        }
        return { messages, evidence: { type: "none" } };
      }
    }
    return { messages: [], evidence: { type: "none" } };
  }

  private handleAppendEntriesReq(msg: Extract<RaftMessage, { type: "AppendEntriesReq" }>): Stage1Result {
    // Fail closed on untagged/malformed payloads or invalid numeric fields BEFORE mutating consensus state.
    if (
      !isNonNegInt(msg.term) ||
      !isNonNegInt(msg.prevLogIdx) ||
      !isNonNegInt(msg.prevLogTerm) ||
      !isNonNegInt(msg.leaderCommit) ||
      !areValidLogEntries(msg.entries)
    ) {
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "AppendEntriesResp",
            term: this.durable.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
            conflictTerm: 0,
            conflictIndex: Math.max(1, this.lastLogIndex() + 1),
          },
        ],
        evidence: { type: "ae", prevLogIdx: 0, prevLogTerm: 0, entries: [] },
      };
    }

    const normalizedEntries = msg.entries.map(cloneEntry);
    const evidence: OriginatingEvidence = {
      type: "ae",
      prevLogIdx: msg.prevLogIdx,
      prevLogTerm: msg.prevLogTerm,
      entries: normalizedEntries,
    };

    if (msg.term > this.durable.currentTerm) {
      this.stepDown(msg.term);
    }
    if (msg.term < this.durable.currentTerm) {
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "AppendEntriesResp",
            term: this.durable.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
            conflictTerm: 0,
            conflictIndex: 1,
          },
        ],
        evidence,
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
    if (msg.prevLogIdx < this.durable.snapshotIndex) {
      const skip = this.durable.snapshotIndex - msg.prevLogIdx;
      if (skip >= normalizedEntries.length) {
        return {
          messages: [
            {
              protocolVersion: RPC_PROTOCOL_VERSION,
              type: "AppendEntriesResp",
              term: this.durable.currentTerm,
              from: this.id,
              to: msg.from,
              success: true,
              matchIdx: this.durable.snapshotIndex,
              conflictTerm: 0,
              conflictIndex: 1,
            },
          ],
          evidence,
        };
      }
      const boundaryTerm = normalizedEntries[skip - 1].term;
      if (boundaryTerm !== this.durable.snapshotTerm) {
        return {
          messages: [
            {
              protocolVersion: RPC_PROTOCOL_VERSION,
              type: "AppendEntriesResp",
              term: this.durable.currentTerm,
              from: this.id,
              to: msg.from,
              success: false,
              matchIdx: 0,
              conflictTerm: 0,
              conflictIndex: this.durable.snapshotIndex + 1,
            },
          ],
          evidence,
        };
      }
      const trimmedEntries = normalizedEntries.slice(skip);
      const conflict = findFirstConflict(this.durable.log, 0, trimmedEntries);
      const candidateLog =
        conflict < trimmedEntries.length ? mergeLog(this.durable.log, 0, trimmedEntries) : this.durable.log;
      const candidateDurable: DurableState =
        candidateLog === this.durable.log ? this.durable : { ...this.durable, log: candidateLog };
      if (!appendEntriesSuffixMatchesDurable(candidateDurable, msg.prevLogIdx, normalizedEntries)) {
        return {
          messages: [
            {
              protocolVersion: RPC_PROTOCOL_VERSION,
              type: "AppendEntriesResp",
              term: this.durable.currentTerm,
              from: this.id,
              to: msg.from,
              success: false,
              matchIdx: 0,
              conflictTerm: 0,
              conflictIndex: this.durable.snapshotIndex + 1,
            },
          ],
          evidence,
        };
      }
      if (candidateLog !== this.durable.log) {
        this.setDurable({ log: candidateLog });
        this.recomputeConfigFromLog();
      }
      const newLogicalLen = this.lastLogIndex();
      const oldCommit = Math.min(this.commitIndex, newLogicalLen);
      const effectiveLeaderCommit = Math.min(msg.leaderCommit, msg.prevLogIdx + normalizedEntries.length);
      this.commitIndex = advanceFollowerCommit(oldCommit, effectiveLeaderCommit, newLogicalLen);
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "AppendEntriesResp",
            term: this.durable.currentTerm,
            from: this.id,
            to: msg.from,
            success: true,
            matchIdx: this.durable.snapshotIndex + trimmedEntries.length,
            conflictTerm: 0,
            conflictIndex: 1,
          },
        ],
        evidence,
      };
    }

    const matches =
      this.durable.snapshotIndex === 0
        ? canAcceptAppend(this.durable.currentTerm, msg.term, this.durable.log, msg.prevLogIdx, msg.prevLogTerm)
        : msg.term >= this.durable.currentTerm &&
          snapPrevLogMatches(
            this.durable.snapshotIndex,
            this.durable.snapshotTerm,
            this.durable.log,
            msg.prevLogIdx,
            msg.prevLogTerm,
          );

    if (!matches) {
      const lastIdx = this.lastLogIndex();
      let conflictTerm = 0;
      let conflictIndex = Math.max(1, lastIdx + 1);
      if (msg.prevLogIdx <= lastIdx && msg.prevLogIdx > this.durable.snapshotIndex) {
        conflictTerm = this.termAt(msg.prevLogIdx);
        let firstOfTerm = msg.prevLogIdx;
        while (firstOfTerm > this.durable.snapshotIndex + 1 && this.termAt(firstOfTerm - 1) === conflictTerm) {
          firstOfTerm -= 1;
        }
        conflictIndex = Math.max(1, firstOfTerm);
      }
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "AppendEntriesResp",
            term: this.durable.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
            conflictTerm,
            conflictIndex,
          },
        ],
        evidence,
      };
    }

    const localPrev = msg.prevLogIdx - this.durable.snapshotIndex;
    const prevConflict = findFirstConflict(this.durable.log, localPrev, normalizedEntries);
    const candidateLog =
      prevConflict < normalizedEntries.length
        ? mergeLog(this.durable.log, localPrev, normalizedEntries)
        : this.durable.log;
    const candidateDurable: DurableState =
      candidateLog === this.durable.log ? this.durable : { ...this.durable, log: candidateLog };
    if (!appendEntriesSuffixMatchesDurable(candidateDurable, msg.prevLogIdx, normalizedEntries)) {
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "AppendEntriesResp",
            term: this.durable.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
            conflictTerm: 0,
            conflictIndex: Math.max(1, msg.prevLogIdx + 1),
          },
        ],
        evidence,
      };
    }
    if (candidateLog !== this.durable.log) {
      this.setDurable({ log: candidateLog });
      this.recomputeConfigFromLog();
    }

    const newLogicalLen = this.lastLogIndex();
    const oldCommit = Math.min(this.commitIndex, newLogicalLen);
    const effectiveLeaderCommit = Math.min(msg.leaderCommit, msg.prevLogIdx + normalizedEntries.length);
    this.commitIndex = advanceFollowerCommit(oldCommit, effectiveLeaderCommit, newLogicalLen);

    return {
      messages: [
        {
          protocolVersion: RPC_PROTOCOL_VERSION,
          type: "AppendEntriesResp",
          term: this.durable.currentTerm,
          from: this.id,
          to: msg.from,
          success: true,
          matchIdx: msg.prevLogIdx + normalizedEntries.length,
          conflictTerm: 0,
          conflictIndex: 1,
        },
      ],
      evidence,
    };
  }

  private handleAppendEntriesResp(msg: Extract<RaftMessage, { type: "AppendEntriesResp" }>): Stage1Result {
    if (!isNonNegInt(msg.term)) return { messages: [], evidence: { type: "none" } };
    if (msg.term > this.durable.currentTerm) {
      this.stepDown(msg.term);
      return { messages: [], evidence: { type: "none" } };
    }
    if (this.role !== "leader" || msg.term !== this.durable.currentTerm) {
      return { messages: [], evidence: { type: "none" } };
    }

    this.ensurePeerTracked(msg.from);
    this.peerContactTick.set(msg.from, this.tickCount);
    const messages: RaftMessage[] = [];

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
        this.advanceLeaderCommit(messages);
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

    return { messages, evidence: { type: "none" } };
  }

  private handleInstallSnapshotReq(msg: Extract<RaftMessage, { type: "InstallSnapshotReq" }>): Stage1Result {
    // Reject malformed, empty-membership, duplicate-voter, or invalid-index snapshots fail-closed
    // BEFORE mutating term, vote, role, leaderId, timers, or persisted state.
    if (
      !isNonNegInt(msg.term) ||
      !isNonNegInt(msg.lastIncludedIndex) ||
      !isNonNegInt(msg.lastIncludedTerm) ||
      typeof msg.data !== "string" ||
      !isValidClusterConfigShape(msg.config) ||
      !isValidVotingConfig(msg.config)
    ) {
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "InstallSnapshotResp",
            term: this.durable.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
          },
        ],
        evidence: { type: "snap", lastIncludedIndex: 0, config: EMPTY_CONFIG },
      };
    }

    const snapConfig = cloneConfig(msg.config);
    const evidence: OriginatingEvidence = {
      type: "snap",
      lastIncludedIndex: msg.lastIncludedIndex,
      config: snapConfig,
    };

    if (msg.term > this.durable.currentTerm) {
      this.stepDown(msg.term);
    }
    if (msg.term < this.durable.currentTerm) {
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "InstallSnapshotResp",
            term: this.durable.currentTerm,
            from: this.id,
            to: msg.from,
            success: false,
            matchIdx: 0,
          },
        ],
        evidence,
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
        this.durable.currentTerm,
        msg.term,
        this.durable.snapshotIndex,
        this.commitIndex,
        msg.lastIncludedIndex,
        snapConfig,
      )
    ) {
      return {
        messages: [
          {
            protocolVersion: RPC_PROTOCOL_VERSION,
            type: "InstallSnapshotResp",
            term: this.durable.currentTerm,
            from: this.id,
            to: msg.from,
            success: true,
            matchIdx: Math.max(this.durable.snapshotIndex, this.commitIndex),
          },
        ],
        evidence,
      };
    }

    const nextLog = installSnapshotSuffix(
      this.durable.snapshotIndex,
      this.durable.log,
      msg.lastIncludedIndex,
      msg.lastIncludedTerm,
    );
    this.setDurable({
      log: nextLog,
      snapshotIndex: msg.lastIncludedIndex,
      snapshotTerm: msg.lastIncludedTerm,
      snapshotData: msg.data,
      snapshotConfig: snapConfig,
    });
    this.commitIndex = Math.max(this.commitIndex, msg.lastIncludedIndex);
    // Do NOT advance `lastApplied` here — Stage 2B `confirmPersist()` enters
    // `applyStatus = "restore_pending"` and Stage 3A `confirmSnapshotRestored()`
    // advances `lastApplied` only after `stateMachine.restore()` succeeds!
    this.recomputeConfigFromLog();

    return {
      messages: [
        {
          protocolVersion: RPC_PROTOCOL_VERSION,
          type: "InstallSnapshotResp",
          term: this.durable.currentTerm,
          from: this.id,
          to: msg.from,
          success: true,
          matchIdx: msg.lastIncludedIndex,
        },
      ],
      evidence,
    };
  }

  private handleInstallSnapshotResp(msg: Extract<RaftMessage, { type: "InstallSnapshotResp" }>): Stage1Result {
    if (!isNonNegInt(msg.term)) return { messages: [], evidence: { type: "none" } };
    if (msg.term > this.durable.currentTerm) {
      this.stepDown(msg.term);
      return { messages: [], evidence: { type: "none" } };
    }
    if (this.role !== "leader" || msg.term !== this.durable.currentTerm || !msg.success) {
      return { messages: [], evidence: { type: "none" } };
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
    if (this.autoAdvanceCommit) {
      this.advanceLeaderCommit(messages);
    }
    if (
      (this.nextIndex.get(msg.from) ?? 1) <= this.lastLogIndex() &&
      this.role === "leader" &&
      (this.isVotingMember(msg.from) || this.catchUpRemovedPeers.has(msg.from))
    ) {
      messages.push(this.buildReplicationMsg(msg.from));
    }
    return { messages, evidence: { type: "none" } };
  }
}
