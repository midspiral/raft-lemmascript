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
  decodeConfigCommand,
  RaftNode,
  type NodeReady,
  type RaftMessage,
} from "./node";
import type { ClusterConfig, RaftStorage } from "./storage-memory";
import type { RaftTransport } from "./transport-memory";

export interface RaftServerOptions<R = unknown> {
  id: string;
  peers: string[];
  storage: RaftStorage;
  transport: RaftTransport;
  stateMachine: StateMachine<R>;
  tickIntervalMs?: number;
  electionTimeoutMin?: number;
  electionTimeoutMax?: number;
  heartbeatInterval?: number;
  /** Automatically compact log when suffix length reaches this threshold (0 = disabled). */
  snapshotThreshold?: number;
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

  private readonly peers: string[];
  private readonly tickIntervalMs: number;
  private readonly electionTimeoutMin: number;
  private readonly electionTimeoutMax: number;
  private readonly heartbeatInterval: number;
  private readonly snapshotThreshold: number;
  private readonly rng?: () => number;

  private _node: RaftNode | null = null;
  private timer: ReturnType<typeof setInterval> | null = null;
  private queue: Promise<void> = Promise.resolve();
  private running = false;
  private pendingProposals = new Map<number, PendingProposal<R>>();

  constructor(options: RaftServerOptions<R>) {
    this.id = options.id;
    this.peers = options.peers;
    this.storage = options.storage;
    this.transport = options.transport;
    this.stateMachine = options.stateMachine;
    this.tickIntervalMs = options.tickIntervalMs ?? 20;
    this.electionTimeoutMin = options.electionTimeoutMin ?? 6;
    this.electionTimeoutMax = options.electionTimeoutMax ?? 12;
    this.heartbeatInterval = options.heartbeatInterval ?? 2;
    this.snapshotThreshold = options.snapshotThreshold ?? 0;
    this.rng = options.rng;
  }

  get node(): RaftNode {
    if (!this._node) throw new Error(`RaftServer ${this.id} has not been started`);
    return this._node;
  }

  get isRunning(): boolean {
    return this.running;
  }

  private enqueue<T>(fn: () => Promise<T>): Promise<T> {
    const run = this.queue.then(fn, fn);
    this.queue = run.then(
      () => {},
      () => {},
    );
    return run;
  }

  async start(): Promise<void> {
    if (this.running) return;
    const persisted = await this.storage.load();
    this._node = new RaftNode({
      id: this.id,
      peers: this.peers,
      persisted,
      electionTimeoutMin: this.electionTimeoutMin,
      electionTimeoutMax: this.electionTimeoutMax,
      heartbeatInterval: this.heartbeatInterval,
      rng: this.rng,
    });
    if (persisted && persisted.snapshotIndex > 0) {
      this.stateMachine.restore(persisted.snapshotData);
    }
    this.running = true;

    await this.transport.start(msg => {
      if (!this.running) return;
      void this.enqueue(async () => {
        if (!this.running || !this._node) return;
        const ready = this._node.stepMessage(msg);
        await this.processReady(ready);
      });
    });

    this.timer = setInterval(() => {
      if (!this.running) return;
      void this.enqueue(async () => {
        if (!this.running || !this._node) return;
        const ready = this._node.tick();
        await this.processReady(ready);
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

  private async processReady(ready: NodeReady): Promise<void> {
    if (!this._node) return;

    // 1. PERSIST BEFORE SEND (Raft Figure 2 durability invariant!)
    if (ready.persist) {
      await this.storage.save(ready.persist);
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
      const cfg = decodeConfigCommand(entry.command);
      let result: R | undefined;
      if (!cfg) {
        result = this.stateMachine.apply(entry.command, entry.index);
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
      const compactRes = this._node.compact(this._node.lastApplied, snapData);
      if (compactRes.ok && compactRes.ready.persist) {
        await this.storage.save(compactRes.ready.persist);
      }
    }

    // 5. Dispatch outbound RPCs AFTER durable persistence completes.
    // Fire concurrently without blocking the state-machine queue on slow/unreachable peers.
    if (ready.messages.length > 0 && this.running) {
      for (const m of ready.messages) {
        void this.transport.send(m).catch(() => {});
      }
    }
  }

  async propose(command: string, timeoutMs = 3000): Promise<ProposeResult<R>> {
    const setup = await this.enqueue(async (): Promise<{ immediate?: ProposeResult<R>; wait?: Promise<ProposeResult<R>> }> => {
      if (!this.running || !this._node) {
        return { immediate: { ok: false, leaderId: null, error: "Server not running" } };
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

      await this.processReady(res.ready);
      return { wait };
    });

    if (setup.immediate) return setup.immediate;
    return setup.wait!;
  }

  async proposeConfigChange(newMembers: string[]): Promise<{ ok: boolean; reason?: string; config?: ClusterConfig }> {
    return this.enqueue(async () => {
      if (!this.running || !this._node) {
        return { ok: false, reason: "Server not running" };
      }
      const res = this._node.proposeConfigChange(newMembers);
      if (!res.ok) {
        return { ok: false, reason: res.reason };
      }
      await this.processReady(res.ready);
      return { ok: true, config: this._node.config };
    });
  }

  async triggerSnapshot(): Promise<boolean> {
    return this.enqueue(async () => {
      if (!this.running || !this._node) return false;
      if (this._node.lastApplied <= this._node.snapshotIndex) return false;
      const snapData = this.stateMachine.snapshot();
      const res = this._node.compact(this._node.lastApplied, snapData);
      if (!res.ok) return false;
      await this.processReady(res.ready);
      return true;
    });
  }
}
