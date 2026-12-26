/**
 * Browser- & Node-safe Raft storage interfaces and `MemoryStorage`.
 */

import type { LogEntry } from "./raft";

export type EntryKind = "command" | "config" | "noop";

export interface RaftLogEntry extends LogEntry {
  kind?: EntryKind;
}

export interface ClusterConfig {
  oldMembers: string[];
  newMembers: string[];
  inJoint: boolean;
}

export interface PersistedState {
  currentTerm: number;
  votedFor: string;
  snapshotIndex: number;
  snapshotTerm: number;
  snapshotData: string;
  snapshotConfig: ClusterConfig;
  log: RaftLogEntry[];
}

export interface RaftStorage {
  load(): Promise<PersistedState | null>;
  save(state: PersistedState): Promise<void>;
}

export function clonePersistedState(s: PersistedState): PersistedState {
  return {
    currentTerm: s.currentTerm,
    votedFor: s.votedFor,
    snapshotIndex: s.snapshotIndex,
    snapshotTerm: s.snapshotTerm,
    snapshotData: s.snapshotData,
    snapshotConfig: {
      oldMembers: [...s.snapshotConfig.oldMembers],
      newMembers: [...s.snapshotConfig.newMembers],
      inJoint: s.snapshotConfig.inJoint,
    },
    log: s.log.map(e =>
      e.kind !== undefined
        ? { term: e.term, command: e.command, kind: e.kind }
        : { term: e.term, command: e.command },
    ),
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
