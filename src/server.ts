/**
 * Async `RaftServer` runtime — thin Stage 1 -> Stage 2 -> Stage 3 I/O driver
 * around Sans-I/O `RaftNode` (`src/node.ts`), durable `RaftStorage`,
 * `RaftTransport`, and pluggable `StateMachine`:
 *
 *   Stage 1 (Admission): `RaftNode` proposes transitions without mutating
 *     confirmed `durable` or releasing effects when persistence is required.
 *   Stage 2 (DurabilityGate): `await storage.save(ready.persist)` ->
 *     `node.confirmPersist()` on success, or `node.failPersist()` + fail-closed
 *     halt on error (never sending unauthorized outbound RPCs).
 *   Stage 3 (Sequential Apply): `pendingSnapshotRestore()` -> `restore()` ->
 *     `confirmSnapshotRestored()`, then `nextEntryToApply()` -> `apply()` ->
 *     `canCompleteProposal()` -> `confirmApplied()`, latching `failApply()` +
 *     fail-closed halt (blocking direct local reads) if the state machine throws.
 */

import type { StateMachine } from "./kv";
import {
  RaftNode,
  type NodeReady,
  type RaftMessage,
} from "./node";
import type { ClusterConfig, RaftStorage } from "./storage-memory";
import type { RaftTransport } from "./transport-memory";

export interface RaftServerOptions<R = unknown> {
  id: string;
  /** Known peer IDs (used as initial voting peers only when `initialMembers` and `join` are unset). */
  peers?: string[];
  /** Explicit initial voting membership; pass `[]` (or `join: true`) for nodes joining an existing cluster. */
  initialMembers?: string[];
  /** Shorthand for `initialMembers: []` when starting a node joining an existing cluster. */
  join?: boolean;
  storage: RaftStorage;
  transport: RaftTransport;
  stateMachine: StateMachine<R>;
  tickIntervalMs?: number;
  electionTimeoutMin?: number;
  electionTimeoutMax?: number;
  heartbeatInterval?: number;
  /** Automatically compact log when suffix length reaches this threshold (0 = disabled). */
  snapshotThreshold?: number;
  /** Raft §8: append a current-term no-op on leader election (default: true). */
  appendNoOpOnElection?: boolean;
  /** Raft §9.6: require Pre-Vote before incrementing term on election timeout (default: true). */
  preVote?: boolean;
  /** Optional hook invoked if the server fails closed due to a persistence or state-machine error. */
  onError?: (err: Error) => void;
  rng?: () => number;
}

export interface ProposeResult<R = unknown> {
  ok: boolean;
  index?: number;
  result?: R;
  leaderId: string | null;
  error?: string;
}

interface PendingProposal<R> {
  index: number;
  term: number;
  command: string;
  resolve: (r: ProposeResult<R>) => void;
  timer: ReturnType<typeof setTimeout>;
}

export class RaftServer<R = unknown> {
  readonly id: string;
  readonly storage: RaftStorage;
  readonly transport: RaftTransport;
  readonly stateMachine: StateMachine<R>;

  private readonly peers?: string[];
  private readonly initialMembers?: string[];
  private readonly join: boolean;
  private readonly tickIntervalMs: number;
  private readonly electionTimeoutMin: number;
  private readonly electionTimeoutMax: number;
  private readonly heartbeatInterval: number;
  private readonly snapshotThreshold: number;
  private readonly appendNoOpOnElection: boolean;
  private readonly preVote: boolean;
  private readonly onError?: (err: Error) => void;
  private readonly rng?: () => number;

  private _node: RaftNode | null = null;
  private timer: ReturnType<typeof setInterval> | null = null;
  private queue: Promise<void> = Promise.resolve();
  private running = false;
  private tickPending = false;
  private hasStartedOnce = false;
  private initialStateSnapshot: string | null = null;
  private fatalError: Error | null = null;
  private fatalErrorKind: string | null = null;
  private pendingProposals = new Map<number, PendingProposal<R>>();

  constructor(options: RaftServerOptions<R>) {
    this.id = options.id;
    this.peers = options.peers;
    this.initialMembers = options.initialMembers;
    this.join = options.join ?? false;
    this.storage = options.storage;
    this.transport = options.transport;
    this.stateMachine = options.stateMachine;
    this.tickIntervalMs = options.tickIntervalMs ?? 20;
    this.electionTimeoutMin = options.electionTimeoutMin ?? 6;
    this.electionTimeoutMax = options.electionTimeoutMax ?? 12;
    this.heartbeatInterval = options.heartbeatInterval ?? 2;
    this.snapshotThreshold = options.snapshotThreshold ?? 0;
    this.appendNoOpOnElection = options.appendNoOpOnElection ?? true;
    this.preVote = options.preVote ?? true;
    this.onError = options.onError;
    this.rng = options.rng;
  }

  get node(): RaftNode {
    if (!this._node) throw new Error(`RaftServer ${this.id} has not been started`);
    return this._node;
  }

  get isRunning(): boolean {
    return this.running;
  }

  get lastError(): Error | null {
    return this.fatalError;
  }

  /**
   * True iff direct local state-machine reads are safe (`running`, no fatal halt,
   * and `node.canReadLocalState()` holds — i.e., `gatePhase !== "halted"` and
   * `applyStatus === "synced"`).
   */
  get canReadLocalState(): boolean {
    return this.running && !this.fatalError && this._node !== null && this._node.canReadLocalState();
  }

  /**
   * Guarded local state-machine read: refuses to expose potentially half-mutated
   * or unrestored state after `failApply()`, `failPersist()`, or before snapshot restore.
   */
  readState<T>(reader: (sm: StateMachine<R>) => T): T {
    if (!this.canReadLocalState) {
      throw new Error(
        this.failureReason("Local state machine unavailable (node stopped, halted, or awaiting snapshot restore)"),
      );
    }
    return reader(this.stateMachine);
  }

  private enqueue<T>(fn: () => Promise<T>): Promise<T> {
    const run = this.queue.then(fn, fn);
    this.queue = run.then(
      () => {},
      () => {},
    );
    return run;
  }

  private failureReason(fallback: string): string {
    if (!this.fatalError) return fallback;
    const prefix = this.fatalErrorKind ?? "Persistence failure";
    return `${prefix}: ${this.fatalError.message}`;
  }

  private async failClosed(err: unknown, kind = "Persistence failure"): Promise<void> {
    const error = err instanceof Error ? err : new Error(String(err));
    this.fatalError = error;
    this.fatalErrorKind = kind;
    this.running = false;
    if (this.timer) {
      clearInterval(this.timer);
      this.timer = null;
    }
    const detail = `${kind}: ${error.message}`;
    for (const p of this.pendingProposals.values()) {
      clearTimeout(p.timer);
      p.resolve({ ok: false, leaderId: null, error: detail });
    }
    this.pendingProposals.clear();
    await this.transport.stop().catch(() => {});
    this.onError?.(error);
  }

  async start(): Promise<void> {
    if (this.running) return;
    this.fatalError = null;
    this.fatalErrorKind = null;
    const persisted = await this.storage.load();
    this._node = new RaftNode({
      id: this.id,
      peers: this.peers,
      initialMembers: this.initialMembers,
      join: this.join,
      persisted,
      electionTimeoutMin: this.electionTimeoutMin,
      electionTimeoutMax: this.electionTimeoutMax,
      heartbeatInterval: this.heartbeatInterval,
      appendNoOpOnElection: this.appendNoOpOnElection,
      preVote: this.preVote,
      rng: this.rng,
    });
    if (!this.hasStartedOnce && typeof this.stateMachine.reset !== "function") {
      this.initialStateSnapshot = this.stateMachine.snapshot();
    }
    const priorStart = this.hasStartedOnce;
    this.hasStartedOnce = true;

    // Stage 3 startup reconstruction: restore durable snapshot if present, or
    // cleanly reset the state machine on in-place restart (snapshotIndex === 0).
    // Never replays uncommitted tail entries in `durable.log` — those only apply
    // once consensus re-establishes `commitIndex`.
    const startupSnap = this._node.pendingSnapshotRestore();
    if (startupSnap) {
      try {
        this.stateMachine.restore(startupSnap.data);
      } catch (err) {
        this._node.failApply();
        await this.failClosed(err, "State machine failure");
        throw err;
      }
      if (!this._node.confirmSnapshotRestored(startupSnap.index)) {
        const err = new Error(`Failed to confirm startup snapshot restoration at index ${startupSnap.index}`);
        this._node.failApply();
        await this.failClosed(err, "State machine failure");
        throw err;
      }
    } else if (priorStart) {
      try {
        if (typeof this.stateMachine.reset === "function") {
          this.stateMachine.reset();
        } else if (this.initialStateSnapshot !== null) {
          this.stateMachine.restore(this.initialStateSnapshot);
        }
      } catch (err) {
        this._node.failApply();
        await this.failClosed(err, "State machine failure");
        throw err;
      }
    }

    this.running = true;

    await this.transport.start(msg => {
      if (!this.running || this.fatalError) return;
      void this.enqueue(async () => {
        if (!this.running || this.fatalError || !this._node) return;
        let ready: NodeReady;
        try {
          ready = this._node.stepMessage(msg);
        } catch (err) {
          await this.failClosed(err, "Consensus failure");
          return;
        }
        await this.processReady(ready);
      });
    });

    this.timer = setInterval(() => {
      if (!this.running || this.fatalError || this.tickPending) return;
      this.tickPending = true;
      void this.enqueue(async () => {
        try {
          if (!this.running || this.fatalError || !this._node) return;
          let ready: NodeReady;
          try {
            ready = this._node.tick();
          } catch (err) {
            await this.failClosed(err, "Consensus failure");
            return;
          }
          await this.processReady(ready);
        } finally {
          this.tickPending = false;
        }
      });
    }, this.tickIntervalMs);
  }

  async stop(): Promise<void> {
    this.running = false;
    if (this.timer) {
      clearInterval(this.timer);
      this.timer = null;
    }
    for (const p of this.pendingProposals.values()) {
      clearTimeout(p.timer);
      p.resolve({ ok: false, leaderId: this._node?.leaderId ?? null, error: "Server stopped" });
    }
    this.pendingProposals.clear();
    await this.queue;
    await this.transport.stop();
  }

  private async processReady(ready: NodeReady): Promise<boolean> {
    if (!this._node || !this.running || this.fatalError) return false;

    // Stage 2: Persisted Release (Path 2B) or Immediate Release (Path 2A)
    let released: NodeReady = ready;
    if (ready.persist) {
      try {
        await this.storage.save(ready.persist);
      } catch (err) {
        this._node.failPersist();
        await this.failClosed(err, "Persistence failure");
        return false;
      }
      if (!this.running || this.fatalError) {
        this._node.failPersist();
        return false;
      }
      try {
        released = this._node.confirmPersist();
      } catch (err) {
        this._node.failApply();
        await this.failClosed(err, "Consensus failure");
        return false;
      }
    }

    // Stage 3A: Snapshot restoration whenever `applyStatus === "restore_pending"`
    const snapToRestore = this._node.pendingSnapshotRestore();
    if (snapToRestore) {
      try {
        this.stateMachine.restore(snapToRestore.data);
      } catch (err) {
        this._node.failApply();
        await this.failClosed(err, "State machine failure");
        return false;
      }
      if (!this._node.confirmSnapshotRestored(snapToRestore.index)) {
        this._node.failApply();
        await this.failClosed(
          new Error(`Failed to confirm snapshot restoration at index ${snapToRestore.index}`),
          "State machine failure",
        );
        return false;
      }
      for (const [idx, pending] of this.pendingProposals.entries()) {
        if (idx <= snapToRestore.index) {
          this.pendingProposals.delete(idx);
          clearTimeout(pending.timer);
          pending.resolve({
            ok: false,
            leaderId: this._node.leaderId,
            error: "Entry superseded by installed snapshot",
          });
        }
      }
    }

    // Stage 3B: Sequential entry application in exact index order (`nextEntryToApply` -> `confirmApplied`)
    while (this.running && !this.fatalError) {
      const entry = this._node.nextEntryToApply();
      if (!entry) break;
      let result: R | undefined;
      if (entry.payload.tag === "command") {
        try {
          result = this.stateMachine.apply(entry.payload.command, entry.index);
        } catch (err) {
          this._node.failApply();
          await this.failClosed(err, "State machine failure");
          return false;
        }
      }
      const pending = this.pendingProposals.get(entry.index);
      const canResolveOk =
        pending !== undefined &&
        this._node.canCompleteProposal(pending.index, pending.term, pending.command);
      if (!this._node.confirmApplied(entry.index)) {
        this._node.failApply();
        await this.failClosed(
          new Error(`Failed to confirm entry application at index ${entry.index}`),
          "State machine failure",
        );
        return false;
      }
      if (pending) {
        this.pendingProposals.delete(entry.index);
        clearTimeout(pending.timer);
        if (canResolveOk) {
          pending.resolve({ ok: true, index: entry.index, result, leaderId: this._node.leaderId });
        } else {
          pending.resolve({
            ok: false,
            leaderId: this._node.leaderId,
            error: "Entry overwritten after leadership change",
          });
        }
      }
    }

    if (!this.running || this.fatalError) return false;

    // Stage 3C: Optional automatic snapshot compaction when suffix grows past threshold
    if (
      this.snapshotThreshold > 0 &&
      this._node.log.length >= this.snapshotThreshold &&
      this._node.lastApplied > this._node.snapshotIndex &&
      this._node.applyStatus === "synced"
    ) {
      let snapData: string;
      try {
        snapData = this.stateMachine.snapshot();
      } catch (err) {
        this._node.failApply();
        await this.failClosed(err, "State machine failure");
        return false;
      }
      const appliedAtCapture = this._node.lastApplied;
      let compactRes: ReturnType<RaftNode["compact"]>;
      try {
        compactRes = this._node.compact(appliedAtCapture, snapData, appliedAtCapture);
      } catch (err) {
        await this.failClosed(err, "Consensus failure");
        return false;
      }
      if (compactRes.ok && compactRes.ready.persist) {
        try {
          await this.storage.save(compactRes.ready.persist);
        } catch (err) {
          this._node.failPersist();
          await this.failClosed(err, "Persistence failure");
          return false;
        }
        if (!this.running || this.fatalError) {
          this._node.failPersist();
          return false;
        }
        try {
          this._node.confirmPersist();
        } catch (err) {
          this._node.failApply();
          await this.failClosed(err, "Consensus failure");
          return false;
        }
      }
    }

    // Dispatch authorized outbound RPCs AFTER durable persistence and Stage 3 succeed.
    if (released.messages.length > 0 && this.running && !this.fatalError) {
      for (const m of released.messages) {
        void this.transport.send(m).catch(() => {});
      }
    }
    return true;
  }

  async propose(command: string, timeoutMs = 3000): Promise<ProposeResult<R>> {
    const setup = await this.enqueue(async (): Promise<{ immediate?: ProposeResult<R>; wait?: Promise<ProposeResult<R>> }> => {
      if (!this.running || this.fatalError || !this._node) {
        return {
          immediate: {
            ok: false,
            leaderId: null,
            error: this.failureReason("Server not running"),
          },
        };
      }
      let res: ReturnType<RaftNode["propose"]>;
      try {
        res = this._node.propose(command);
      } catch (err) {
        await this.failClosed(err, "Consensus failure");
        return {
          immediate: {
            ok: false,
            leaderId: null,
            error: this.failureReason("Consensus failure"),
          },
        };
      }
      if (!res.ok || res.index === undefined || res.term === undefined) {
        return { immediate: { ok: false, leaderId: res.leaderId, error: "Not leader" } };
      }
      const propIndex = res.index;
      const propTerm = res.term;

      // Clear and reject any superseded waiter still occupying `propIndex` from an earlier term.
      const superseded = this.pendingProposals.get(propIndex);
      if (superseded) {
        this.pendingProposals.delete(propIndex);
        clearTimeout(superseded.timer);
        superseded.resolve({
          ok: false,
          leaderId: this._node?.leaderId ?? null,
          error: "Entry overwritten after leadership change",
        });
      }

      // Register pending promise BEFORE processReady so single-node commits resolve inside Stage 3B.
      let pendingRef!: PendingProposal<R>;
      const wait = new Promise<ProposeResult<R>>(resolve => {
        const timer = setTimeout(() => {
          if (this.pendingProposals.get(propIndex) === pendingRef) {
            this.pendingProposals.delete(propIndex);
          }
          resolve({ ok: false, leaderId: this._node?.leaderId ?? null, error: "Commit timeout" });
        }, timeoutMs);
        pendingRef = { index: propIndex, term: propTerm, command, resolve, timer };
        this.pendingProposals.set(propIndex, pendingRef);
      });

      const ok = await this.processReady(res.ready);
      if (!ok) {
        if (this.pendingProposals.get(propIndex) === pendingRef) {
          this.pendingProposals.delete(propIndex);
          clearTimeout(pendingRef.timer);
        }
        return {
          immediate: {
            ok: false,
            leaderId: null,
            error: this.failureReason("Server stopped"),
          },
        };
      }
      return { wait };
    });

    if (setup.immediate) return setup.immediate;
    return setup.wait!;
  }

  async proposeConfigChange(newMembers: string[]): Promise<{ ok: boolean; reason?: string; config?: ClusterConfig }> {
    return this.enqueue(async () => {
      if (!this.running || this.fatalError || !this._node) {
        return {
          ok: false,
          reason: this.failureReason("Server not running"),
        };
      }
      let res: ReturnType<RaftNode["proposeConfigChange"]>;
      try {
        res = this._node.proposeConfigChange(newMembers);
      } catch (err) {
        await this.failClosed(err, "Consensus failure");
        return {
          ok: false,
          reason: this.failureReason("Consensus failure"),
        };
      }
      if (!res.ok) {
        return { ok: false, reason: res.reason };
      }
      const ok = await this.processReady(res.ready);
      if (!ok) {
        return {
          ok: false,
          reason: this.failureReason("Server stopped"),
        };
      }
      return { ok: true, config: this._node.config };
    });
  }

  async triggerSnapshot(): Promise<boolean> {
    return this.enqueue(async () => {
      if (!this.running || this.fatalError || !this._node) return false;
      if (!this._node.canReadLocalState() || this._node.lastApplied <= this._node.snapshotIndex) return false;
      let snapData: string;
      try {
        snapData = this.stateMachine.snapshot();
      } catch (err) {
        this._node.failApply();
        await this.failClosed(err, "State machine failure");
        return false;
      }
      const appliedAtCapture = this._node.lastApplied;
      let res: ReturnType<RaftNode["compact"]>;
      try {
        res = this._node.compact(appliedAtCapture, snapData, appliedAtCapture);
      } catch (err) {
        await this.failClosed(err, "Consensus failure");
        return false;
      }
      if (!res.ok) return false;
      return await this.processReady(res.ready);
    });
  }
}
