/**
 * Replicated Key-Value `StateMachine` with deterministic JSON snapshots.
 *
 * Commands:
 *   - `{ op: "set", key, value }` -> sets key, returns previous value or null
 *   - `{ op: "del", key }`        -> deletes key, returns boolean
 *   - `{ op: "cas", key, expected, value }` -> compare-and-swap, returns boolean
 */

export interface StateMachine<Result = unknown> {
  apply(command: string, index: number): Result;
  snapshot(): string;
  restore(data: string): void;
  /** Optional reset called when an existing `RaftServer` restarts in-place with no snapshot. */
  reset?(): void;
}

export type KVCommand =
  | { op: "set"; key: string; value: string }
  | { op: "del"; key: string }
  | { op: "cas"; key: string; expected: string | null; value: string };

export class KVStateMachine implements StateMachine<unknown> {
  private store = new Map<string, string>();
  lastAppliedIndex = 0;

  get(key: string): string | undefined {
    return this.store.get(key);
  }

  entries(): Record<string, string> {
    const out: Record<string, string> = {};
    for (const k of [...this.store.keys()].sort()) {
      Object.defineProperty(out, k, {
        value: this.store.get(k)!,
        enumerable: true,
        writable: true,
        configurable: true,
      });
    }
    return out;
  }

  apply(command: string, index: number): unknown {
    this.lastAppliedIndex = index;
    const cmd = JSON.parse(command) as KVCommand;
    switch (cmd.op) {
      case "set": {
        const prev = this.store.get(cmd.key) ?? null;
        this.store.set(cmd.key, cmd.value);
        return prev;
      }
      case "del":
        return this.store.delete(cmd.key);
      case "cas": {
        const cur = this.store.get(cmd.key) ?? null;
        if (cur !== cmd.expected) return false;
        this.store.set(cmd.key, cmd.value);
        return true;
      }
    }
  }

  snapshot(): string {
    const pairs: [string, string][] = [...this.store.keys()].sort().map(k => [k, this.store.get(k)!]);
    return JSON.stringify({ lastAppliedIndex: this.lastAppliedIndex, pairs });
  }

  reset(): void {
    this.store.clear();
    this.lastAppliedIndex = 0;
  }

  restore(data: string): void {
    if (!data) {
      this.reset();
      return;
    }
    const parsed = JSON.parse(data) as {
      lastAppliedIndex?: number;
      pairs?: [string, string][];
      entries?: Record<string, string>;
    };
    if (Array.isArray(parsed.pairs)) {
      this.store = new Map(parsed.pairs);
    } else {
      this.store = new Map(Object.entries(parsed.entries ?? {}));
    }
    this.lastAppliedIndex = parsed.lastAppliedIndex ?? 0;
  }
}
