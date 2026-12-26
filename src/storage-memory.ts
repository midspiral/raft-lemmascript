/**
 * Browser- & Node-safe Raft storage interfaces and `MemoryStorage`.
 */

import {
  WAL_FORMAT_VERSION,
  cloneConfig,
  cloneEntry,
  decodePersistedState,
} from "./codec";
import type { ClusterConfig, EntryPayload, LogEntry } from "./raft";

export { WAL_FORMAT_VERSION, decodePersistedState };
export type { ClusterConfig, EntryPayload, LogEntry };

export interface PersistedState {
  formatVersion: number;
  currentTerm: number;
  votedFor: string;
  snapshotIndex: number;
  snapshotTerm: number;
  snapshotData: string;
  snapshotConfig: ClusterConfig;
  log: LogEntry[];
}

export interface RaftStorage {
  load(): Promise<PersistedState | null>;
  save(state: PersistedState): Promise<void>;
}

export function clonePersistedState(s: PersistedState): PersistedState {
  return {
    formatVersion: s.formatVersion,
    currentTerm: s.currentTerm,
    votedFor: s.votedFor,
    snapshotIndex: s.snapshotIndex,
    snapshotTerm: s.snapshotTerm,
    snapshotData: s.snapshotData,
    snapshotConfig: cloneConfig(s.snapshotConfig),
    log: s.log.map(cloneEntry),
  };
}

export class MemoryStorage implements RaftStorage {
  private state: PersistedState | null = null;
  saveCount = 0;

  async load(): Promise<PersistedState | null> {
    return this.state ? clonePersistedState(this.state) : null;
  }

  async save(state: PersistedState): Promise<void> {
    this.state = clonePersistedState(state);
    this.saveCount += 1;
  }
}
