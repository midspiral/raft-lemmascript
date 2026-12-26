/**
 * Crash-safe Node.js `FileStorage` + re-exports of browser-safe storage primitives.
 */

import { existsSync, mkdirSync, readFileSync } from "node:fs";
import { open, rename, unlink } from "node:fs/promises";
import path from "node:path";
import {
  clonePersistedState,
  type PersistedState,
  type RaftStorage,
} from "./storage-memory";

export * from "./storage-memory";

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

    try {
      await rename(tmpPath, this.filePath);
    } catch (err) {
      await unlink(tmpPath).catch(() => {});
      throw err;
    }

    try {
      const dirFh = await open(this.dirPath, "r");
      try {
        await dirFh.sync();
      } finally {
        await dirFh.close();
      }
    } catch {
      // Some filesystems disallow fsync on directory fds.
    }

    this.saveCount += 1;
  }
}
