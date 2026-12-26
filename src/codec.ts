/**
 * Strict versioned boundary codecs and constructors for `raft-lemmascript`.
 *
 * Enforces fail-closed validation at the WAL and RPC JSON boundaries before any
 * untrusted object reaches `RaftNode` or the verified core in `src/raft.ts`:
 *   - WAL format version 3: requires structured `LogEntry = { term, payload: EntryPayload }`
 *     and validated `ClusterConfig` (unique non-empty member IDs whenever voting).
 *   - RPC protocol version 2: requires explicit `protocolVersion === 2`, well-typed
 *     semantic `EntryPayload` on every `AppendEntriesReq` entry, and valid config shape.
 */

import {
  isValidConfigPayload,
  isValidVotingConfig,
  type ClusterConfig,
  type EntryPayload,
  type LogEntry,
} from "./raft";
import type { RaftMessage } from "./node";
import type { PersistedState } from "./storage-memory";

export const WAL_FORMAT_VERSION = 3;
export const RPC_PROTOCOL_VERSION = 2;

export const EMPTY_CONFIG: ClusterConfig = Object.freeze({
  oldMembers: [],
  newMembers: [],
  inJoint: false,
}) as ClusterConfig;

export function cloneConfig(cfg: ClusterConfig): ClusterConfig {
  return {
    oldMembers: [...cfg.oldMembers],
    newMembers: [...cfg.newMembers],
    inJoint: cfg.inJoint,
  };
}

export function clonePayload(p: EntryPayload): EntryPayload {
  switch (p.tag) {
    case "command":
      return { tag: "command", command: p.command };
    case "config":
      return {
        tag: "config",
        oldMembers: [...p.oldMembers],
        newMembers: [...p.newMembers],
        inJoint: p.inJoint,
      };
    case "noop":
      return { tag: "noop" };
  }
}

export function cloneEntry(e: LogEntry): LogEntry {
  return { term: e.term, payload: clonePayload(e.payload) };
}

export function commandEntry(term: number, command: string): LogEntry {
  return { term, payload: { tag: "command", command } };
}

export function configEntry(term: number, cfg: ClusterConfig): LogEntry {
  return {
    term,
    payload: {
      tag: "config",
      oldMembers: [...cfg.oldMembers],
      newMembers: [...cfg.newMembers],
      inJoint: cfg.inJoint,
    },
  };
}

export function noopEntry(term: number): LogEntry {
  return { term, payload: { tag: "noop" } };
}

export function configFromPayload(p: EntryPayload): ClusterConfig | null {
  if (p.tag !== "config") return null;
  return {
    oldMembers: [...p.oldMembers],
    newMembers: [...p.newMembers],
    inJoint: p.inJoint,
  };
}

function isNonNegInt(v: unknown): v is number {
  return typeof v === "number" && Number.isInteger(v) && v >= 0;
}

export function isStringArray(v: unknown): v is string[] {
  if (!Array.isArray(v)) return false;
  for (let i = 0; i < v.length; i++) {
    if (!(i in v) || typeof v[i] !== "string") return false;
  }
  return true;
}

export function isNonEmptyStringArray(v: unknown): v is string[] {
  if (!Array.isArray(v)) return false;
  for (let i = 0; i < v.length; i++) {
    if (!(i in v) || typeof v[i] !== "string" || v[i] === "") return false;
  }
  return true;
}

export function areValidLogEntries(v: unknown): v is LogEntry[] {
  if (!Array.isArray(v)) return false;
  for (let i = 0; i < v.length; i++) {
    if (!(i in v) || !isValidLogEntry(v[i])) return false;
  }
  return true;
}

export function isValidClusterConfigShape(v: unknown): v is ClusterConfig {
  if (!v || typeof v !== "object") return false;
  const c = v as Record<string, unknown>;
  return isStringArray(c.oldMembers) && isStringArray(c.newMembers) && typeof c.inJoint === "boolean";
}

export function isEmptyConfig(cfg: ClusterConfig): boolean {
  return cfg.oldMembers.length === 0 && cfg.newMembers.length === 0 && !cfg.inJoint;
}

export function isValidEntryPayload(raw: unknown): raw is EntryPayload {
  if (!raw || typeof raw !== "object") return false;
  const p = raw as Record<string, unknown>;
  if (p.tag === "noop") return true;
  if (p.tag === "command") return typeof p.command === "string";
  if (p.tag === "config") {
    if (!isStringArray(p.oldMembers) || !isStringArray(p.newMembers) || typeof p.inJoint !== "boolean") {
      return false;
    }
    return isValidConfigPayload({
      tag: "config",
      oldMembers: p.oldMembers,
      newMembers: p.newMembers,
      inJoint: p.inJoint,
    });
  }
  return false;
}

export function isValidLogEntry(raw: unknown): raw is LogEntry {
  if (!raw || typeof raw !== "object") return false;
  const e = raw as Record<string, unknown>;
  if (!isNonNegInt(e.term)) return false;
  return isValidEntryPayload(e.payload);
}

/**
 * Strictly validates and clones a persisted WAL payload.
 * Rejects every unversioned or legacy WAL (formatVersion !== 3), untagged entries,
 * invalid/duplicate voting configs, and empty-membership compacted snapshots.
 */
export function decodePersistedState(raw: unknown): PersistedState {
  if (!raw || typeof raw !== "object") {
    throw new Error("Invalid persisted Raft state: expected an object");
  }
  const s = raw as Record<string, unknown>;
  if (s.formatVersion !== WAL_FORMAT_VERSION) {
    throw new Error(
      `Unsupported Raft WAL formatVersion (${String(s.formatVersion ?? "unversioned")}): expected ${WAL_FORMAT_VERSION}. Unversioned or legacy WAL files cannot be replayed safely.`,
    );
  }
  if (!isNonNegInt(s.currentTerm)) {
    throw new Error("Invalid persisted Raft state: currentTerm must be a non-negative integer");
  }
  if (typeof s.votedFor !== "string") {
    throw new Error("Invalid persisted Raft state: votedFor must be a string");
  }
  if (!isNonNegInt(s.snapshotIndex)) {
    throw new Error("Invalid persisted Raft state: snapshotIndex must be a non-negative integer");
  }
  if (!isNonNegInt(s.snapshotTerm)) {
    throw new Error("Invalid persisted Raft state: snapshotTerm must be a non-negative integer");
  }
  if (typeof s.snapshotData !== "string") {
    throw new Error("Invalid persisted Raft state: snapshotData must be a string");
  }
  if (!isValidClusterConfigShape(s.snapshotConfig)) {
    throw new Error("Invalid persisted Raft state: snapshotConfig is malformed");
  }
  const snapCfg = s.snapshotConfig;
  if (s.snapshotIndex > 0) {
    if (!isValidVotingConfig(snapCfg)) {
      throw new Error("Invalid persisted Raft state: compacted snapshotConfig must be a valid unique voting configuration");
    }
  } else if (!isEmptyConfig(snapCfg) && !isValidVotingConfig(snapCfg)) {
    throw new Error("Invalid persisted Raft state: bootstrap snapshotConfig must be empty (joiner) or a valid unique voting configuration");
  }
  if (!Array.isArray(s.log)) {
    throw new Error("Invalid persisted Raft state: log must be an array");
  }
  const log: LogEntry[] = [];
  for (let i = 0; i < s.log.length; i++) {
    const entry = s.log[i];
    if (!isValidLogEntry(entry)) {
      throw new Error(`Unsupported or corrupt persisted Raft log entry at offset ${i}`);
    }
    log.push(cloneEntry(entry));
  }
  return {
    formatVersion: WAL_FORMAT_VERSION,
    currentTerm: s.currentTerm,
    votedFor: s.votedFor,
    snapshotIndex: s.snapshotIndex,
    snapshotTerm: s.snapshotTerm,
    snapshotData: s.snapshotData,
    snapshotConfig: cloneConfig(snapCfg),
    log,
  };
}

/**
 * Strictly validates an inbound wire RPC message.
 * Rejects missing/mismatched `protocolVersion`, untagged entries, or malformed fields.
 */
export function decodeRaftMessage(raw: unknown): RaftMessage {
  if (!raw || typeof raw !== "object") {
    throw new Error("Invalid Raft RPC: expected an object");
  }
  const m = raw as Record<string, unknown>;
  if (m.protocolVersion !== RPC_PROTOCOL_VERSION) {
    throw new Error(
      `Unsupported Raft RPC protocolVersion (${String(m.protocolVersion ?? "unversioned")}): expected ${RPC_PROTOCOL_VERSION}`,
    );
  }
  if (!isNonNegInt(m.term) || typeof m.from !== "string" || m.from === "" || typeof m.to !== "string" || m.to === "") {
    throw new Error("Invalid Raft RPC header (term/from/to)");
  }
  switch (m.type) {
    case "PreVoteReq":
    case "RequestVoteReq":
      if (!isNonNegInt(m.lastLogIdx) || !isNonNegInt(m.lastLogTerm)) {
        throw new Error(`Invalid ${m.type}: lastLogIdx/lastLogTerm must be non-negative integers`);
      }
      return {
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: m.type,
        term: m.term,
        from: m.from,
        to: m.to,
        lastLogIdx: m.lastLogIdx,
        lastLogTerm: m.lastLogTerm,
      };
    case "PreVoteResp":
    case "RequestVoteResp":
      if (typeof m.granted !== "boolean") {
        throw new Error(`Invalid ${m.type}: granted must be boolean`);
      }
      return {
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: m.type,
        term: m.term,
        from: m.from,
        to: m.to,
        granted: m.granted,
      };
    case "AppendEntriesReq": {
      if (!isNonNegInt(m.prevLogIdx) || !isNonNegInt(m.prevLogTerm) || !isNonNegInt(m.leaderCommit)) {
        throw new Error("Invalid AppendEntriesReq: prevLogIdx/prevLogTerm/leaderCommit must be non-negative integers");
      }
      if (!areValidLogEntries(m.entries)) {
        throw new Error("Invalid AppendEntriesReq: every entry must be a valid semantic LogEntry");
      }
      return {
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: "AppendEntriesReq",
        term: m.term,
        from: m.from,
        to: m.to,
        prevLogIdx: m.prevLogIdx,
        prevLogTerm: m.prevLogTerm,
        entries: m.entries.map(cloneEntry),
        leaderCommit: m.leaderCommit,
      };
    }
    case "AppendEntriesResp":
      if (
        typeof m.success !== "boolean" ||
        !isNonNegInt(m.matchIdx) ||
        !isNonNegInt(m.conflictTerm) ||
        !isNonNegInt(m.conflictIndex)
      ) {
        throw new Error("Invalid AppendEntriesResp fields");
      }
      return {
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: "AppendEntriesResp",
        term: m.term,
        from: m.from,
        to: m.to,
        success: m.success,
        matchIdx: m.matchIdx,
        conflictTerm: m.conflictTerm,
        conflictIndex: m.conflictIndex,
      };
    case "InstallSnapshotReq":
      if (
        !isNonNegInt(m.lastIncludedIndex) ||
        !isNonNegInt(m.lastIncludedTerm) ||
        typeof m.data !== "string" ||
        !isValidClusterConfigShape(m.config) ||
        !isValidVotingConfig(m.config)
      ) {
        throw new Error("Invalid InstallSnapshotReq fields");
      }
      return {
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: "InstallSnapshotReq",
        term: m.term,
        from: m.from,
        to: m.to,
        lastIncludedIndex: m.lastIncludedIndex,
        lastIncludedTerm: m.lastIncludedTerm,
        data: m.data,
        config: cloneConfig(m.config),
      };
    case "InstallSnapshotResp":
      if (typeof m.success !== "boolean" || !isNonNegInt(m.matchIdx)) {
        throw new Error("Invalid InstallSnapshotResp fields");
      }
      return {
        protocolVersion: RPC_PROTOCOL_VERSION,
        type: "InstallSnapshotResp",
        term: m.term,
        from: m.from,
        to: m.to,
        success: m.success,
        matchIdx: m.matchIdx,
      };
    default:
      throw new Error(`Unknown Raft RPC type: ${String(m.type)}`);
  }
}
