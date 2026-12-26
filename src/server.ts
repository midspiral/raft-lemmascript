/**
 * Async `RaftServer` runtime combining:
 *   - Sans-I/O `RaftNode` (backed by Dafny-verified `src/raft.ts`)
 *   - Durable `RaftStorage` (`FileStorage` / `MemoryStorage`)
 *   - Network `RaftTransport` (`HttpTransport` / `InMemoryTransport`)
 *   - Pluggable `StateMachine` (`KVStateMachine` or custom)
 *
 * Strictly enforces Raft's persist-before-send invariant: every outbound RPC in
 * `NodeReady.messages` is dispatched ONLY AFTER `await storage.save(ready.persist)`
 * has resolved. All node mutations are serialized through an internal async queue
 * so concurrent RPCs, ticks, and proposals never race on disk or state.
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
  /** Optional hook invoked if the server fails closed due to a storage persistence error. */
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

  private enqueue<T>(fn: () => Promise<T>): Promise<T> {
    const run = this.queue.then(fn, fn);
    this.queue = run.then(
      () => {},
      () => {},
    );
    return run;
  }

  private failureReason(fallback: string): string {
    return this.fatalError ? `Persistence failure: ${this.fatalError.message}` : fallback;
  }

  private async failClosed(err: unknown): Promise<void> {
    const error = err instanceof Error ? err : new Error(String(err));
    this.fatalError = error;
    this.running = false;
    if (this.timer) {
      clearInterval(this.timer);
      this.timer = null;
    }
    const detail = `Persistence failure: ${error.message}`;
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
    if (persisted && persisted.snapshotIndex > 0) {
      this.stateMachine.restore(persisted.snapshotData);
    } else if (this.hasStartedOnce) {
      if (typeof this.stateMachine.reset === "function") {
        this.stateMachine.reset();
      } else if (this.initialStateSnapshot !== null) {
        this.stateMachine.restore(this.initialStateSnapshot);
      }
    }
    this.hasStartedOnce = true;
    this.running = true;

    await this.transport.start(msg => {
      if (!this.running || this.fatalError) return;
      void this.enqueue(async () => {
        if (!this.running || this.fatalError || !this._node) return;
        const ready = this._node.stepMessage(msg);
        await this.processReady(ready);
      });
    });

    this.timer = setInterval(() => {
      if (!this.running || this.fatalError || this.tickPending) return;
      this.tickPending = true;
      void this.enqueue(async () => {
        try {
          if (!this.running || this.fatalError || !this._node) return;
          const ready = this._node.tick();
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

    // 1. PERSIST BEFORE SEND (Raft Figure 2 durability invariant; fail closed on any save error!)
    if (ready.persist) {
      try {
        await this.storage.save(ready.persist);
      } catch (err) {
        await this.failClosed(err);
        return false;
      }
      if (!this.running || this.fatalError) return false;
    }

    // 2. Apply any installed snapshot to state machine
    if (ready.installedSnapshot) {
      this.stateMachine.restore(ready.installedSnapshot.data);
      for (const [idx, pending] of this.pendingProposals.entries()) {
        if (idx <= ready.installedSnapshot.index) {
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

    // 3. Apply newly committed log entries in exact index order
    for (const entry of ready.committedEntries) {
      let result: R | undefined;
      if (entry.payload.tag === "command") {
        result = this.stateMachine.apply(entry.payload.command, entry.index);
      }
      const pending = this.pendingProposals.get(entry.index);
      if (pending) {
        this.pendingProposals.delete(entry.index);
        clearTimeout(pending.timer);
        if (pending.term === entry.term) {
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

    // 4. Optional automatic snapshot compaction when suffix grows past threshold
    if (
      this.snapshotThreshold > 0 &&
      this._node.log.length >= this.snapshotThreshold &&
      this._node.lastApplied > this._node.snapshotIndex
    ) {
      const snapData = this.stateMachine.snapshot();
      const compactRes = this._node.compact(this._node.lastApplied, snapData, this._node.lastApplied);
      if (compactRes.ok && compactRes.ready.persist) {
        try {
          await this.storage.save(compactRes.ready.persist);
        } catch (err) {
          await this.failClosed(err);
          return false;
        }
        if (!this.running || this.fatalError) return false;
      }
    }

    // 5. Dispatch outbound RPCs AFTER durable persistence completes.
    // Fire concurrently without blocking the state-machine queue on slow/unreachable peers.
    if (ready.messages.length > 0 && this.running && !this.fatalError) {
      for (const m of ready.messages) {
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
            error: this.fatalError ? `Persistence failure: ${this.fatalError.message}` : "Server not running",
          },
        };
      }
      const res = this._node.propose(command);
      if (!res.ok || res.index === undefined) {
        return { immediate: { ok: false, leaderId: res.leaderId, error: "Not leader" } };
      }
      const propIndex = res.index;
      const propTerm = this._node.currentTerm;

      // Register pending promise BEFORE processReady in case single-node commits synchronously
      const wait = new Promise<ProposeResult<R>>(resolve => {
        const timer = setTimeout(() => {
          this.pendingProposals.delete(propIndex);
          resolve({ ok: false, leaderId: this._node?.leaderId ?? null, error: "Commit timeout" });
        }, timeoutMs);
        this.pendingProposals.set(propIndex, { index: propIndex, term: propTerm, resolve, timer });
      });

      const ok = await this.processReady(res.ready);
      if (!ok) {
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
      const res = this._node.proposeConfigChange(newMembers);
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
      if (this._node.lastApplied <= this._node.snapshotIndex) return false;
      const snapData = this.stateMachine.snapshot();
      const res = this._node.compact(this._node.lastApplied, snapData, this._node.lastApplied);
      if (!res.ok) return false;
      return await this.processReady(res.ready);
    });
  }
}
