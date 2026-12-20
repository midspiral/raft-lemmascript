/**
 * Pluggable durable storage for Raft nodes (`MemoryStorage` and crash-safe `FileStorage`).
 *
 * Raft §5.1 / Figure 2 requires `currentTerm`, `votedFor`, `log`, and any installed
 * snapshot metadata to be durably persisted BEFORE responding to RPCs.
 * `FileStorage` enforces crash-atomic writes via temp file + `fsync` + atomic `rename`
 * + directory `fsync`.
 */

import { existsSync, mkdirSync, readFileSync } from "node:fs";
import { open, rename, unlink } from "node:fs/promises";
import path from "node:path";
import type { LogEntry } from "./raft";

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
  log: LogEntry[];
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
    log: s.log.map(e => ({ term: e.term, command: e.command })),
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

export class FileStorage implements RaftStorage {
  private readonly filePath: string;
  private readonly dirPath: string;
  private writeSeq = 0;
  saveCount = 0;

  constructor(filePath: string) {
    this.filePath = path.resolve(filePath);
    this.dirPath = path.dirname(this.filePath);
  }

  async load(): Promise<PersistedState | null> {
    if (!existsSync(this.filePath)) return null;
    const raw = readFileSync(this.filePath, "utf8");
    const parsed = JSON.parse(raw) as PersistedState;
    return clonePersistedState(parsed);
  }

  async save(state: PersistedState): Promise<void> {
    mkdirSync(this.dirPath, { recursive: true });
    const tmpPath = `${this.filePath}.tmp.${process.pid}.${++this.writeSeq}`;
    const payload = JSON.stringify(state) + "\n";

    let fh = await open(tmpPath, "w", 0o600);
    try {
      await fh.writeFile(payload, "utf8");
      await fh.sync();
    } catch (err) {
      await fh.close().catch(() => {});
      await unlink(tmpPath).catch(() => {});
      throw err;
    }
    await fh.close();

    await rename(tmpPath, this.filePath);

    // Best-effort directory fsync to make rename durable across power loss.
    try {
      const dirFh = await open(this.dirPath, "r");
      try {
        await dirFh.sync();
      } finally {
        await dirFh.close();
      }
    } catch {
      // Some platforms/filesystems disallow fsync on directory fds; ignore.
    }

    this.saveCount += 1;
  }
}
