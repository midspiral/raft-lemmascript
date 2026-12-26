/**
 * Browser- & Node-safe Raft storage interfaces and `MemoryStorage`.
 */

import type { LogEntry } from "./raft";

export const WAL_FORMAT_VERSION = 2;

export type EntryKind = "command" | "config" | "noop";

export const VALID_ENTRY_KINDS: ReadonlySet<EntryKind> = new Set(["command", "config", "noop"]);

export interface RaftLogEntry extends LogEntry {
  kind: EntryKind;
}

export interface ClusterConfig {
  oldMembers: string[];
  newMembers: string[];
  inJoint: boolean;
}

export interface PersistedState {
  formatVersion: number;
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

function isStringArray(v: unknown): v is string[] {
  return Array.isArray(v) && v.every(item => typeof item === "string");
}

export function isValidClusterConfig(v: unknown): v is ClusterConfig {
  if (!v || typeof v !== "object") return false;
  const c = v as Record<string, unknown>;
  return isStringArray(c.oldMembers) && isStringArray(c.newMembers) && typeof c.inJoint === "boolean";
}

export function isValidRaftLogEntry(entry: unknown): entry is RaftLogEntry {
  if (!entry || typeof entry !== "object") return false;
  const e = entry as Record<string, unknown>;
  if (typeof e.term !== "number" || !Number.isInteger(e.term) || e.term < 0) return false;
  if (typeof e.command !== "string") return false;
  if (typeof e.kind !== "string" || !VALID_ENTRY_KINDS.has(e.kind as EntryKind)) return false;
  if (e.kind === "config") {
    const rawCfg = e.command.startsWith("__raft_cfg__:") ? e.command.slice("__raft_cfg__:".length) : e.command;
    let parsed: unknown;
    try {
      parsed = JSON.parse(rawCfg);
    } catch {
      return false;
    }
    if (!isValidClusterConfig(parsed)) return false;
  }
  return true;
}

/**
 * Strictly validates a loaded WAL / persisted state payload.
 * Rejects unversioned/legacy WAL formats (where internal config/noop entries
 * lacked explicit `kind` tags and could be misread as application commands).
 */
export function validatePersistedState(raw: unknown): PersistedState {
  if (!raw || typeof raw !== "object") {
    throw new Error("Invalid persisted Raft state: expected an object");
  }
  const s = raw as Record<string, unknown>;
  if (s.formatVersion !== WAL_FORMAT_VERSION) {
    throw new Error(
      `Unsupported Raft WAL formatVersion (${String(s.formatVersion ?? "unversioned")}): expected ${WAL_FORMAT_VERSION}. Unversioned WAL files cannot be replayed safely.`,
    );
  }
  if (typeof s.currentTerm !== "number" || !Number.isInteger(s.currentTerm) || s.currentTerm < 0) {
    throw new Error("Invalid persisted Raft state: currentTerm must be a non-negative integer");
  }
  if (typeof s.votedFor !== "string") {
    throw new Error("Invalid persisted Raft state: votedFor must be a string");
  }
  if (typeof s.snapshotIndex !== "number" || !Number.isInteger(s.snapshotIndex) || s.snapshotIndex < 0) {
    throw new Error("Invalid persisted Raft state: snapshotIndex must be a non-negative integer");
  }
  if (typeof s.snapshotTerm !== "number" || !Number.isInteger(s.snapshotTerm) || s.snapshotTerm < 0) {
    throw new Error("Invalid persisted Raft state: snapshotTerm must be a non-negative integer");
  }
  if (typeof s.snapshotData !== "string") {
    throw new Error("Invalid persisted Raft state: snapshotData must be a string");
  }
  if (!isValidClusterConfig(s.snapshotConfig)) {
    throw new Error("Invalid persisted Raft state: snapshotConfig is malformed");
  }
  if (!Array.isArray(s.log)) {
    throw new Error("Invalid persisted Raft state: log must be an array");
  }
  for (let i = 0; i < s.log.length; i++) {
    const entry = s.log[i];
    if (!entry || typeof entry !== "object") {
      throw new Error(`Invalid persisted Raft log entry at offset ${i}: expected an object`);
    }
    const e = entry as Record<string, unknown>;
    if (typeof e.term !== "number" || !Number.isInteger(e.term) || e.term < 0) {
      throw new Error(`Invalid persisted Raft log entry at offset ${i}: term must be a non-negative integer`);
    }
    if (typeof e.command !== "string") {
      throw new Error(`Invalid persisted Raft log entry at offset ${i}: command must be a string`);
    }
    if (typeof e.kind !== "string" || !VALID_ENTRY_KINDS.has(e.kind as EntryKind)) {
      throw new Error(
        `Unsupported persisted Raft log entry at offset ${i}: missing or invalid entry kind (${String(e.kind)})`,
      );
    }
    if (!isValidRaftLogEntry(entry)) {
      throw new Error(`Corrupt persisted Raft config entry at offset ${i}: invalid ClusterConfig JSON`);
    }
  }
  return clonePersistedState(s as unknown as PersistedState);
}

export function clonePersistedState(s: PersistedState): PersistedState {
  return {
    formatVersion: s.formatVersion,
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
    log: s.log.map(e => ({ term: e.term, command: e.command, kind: e.kind })),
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
