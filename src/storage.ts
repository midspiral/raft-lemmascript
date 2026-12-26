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

export interface FileStorageFsOps {
  open?: typeof open;
  rename?: typeof rename;
  unlink?: typeof unlink;
}

const UNSUPPORTED_DIR_SYNC_CODES = new Set([
  "EINVAL",
  "ENOTSUP",
  "EOPNOTSUPP",
  "EISDIR",
  ...(process.platform === "win32" ? ["EPERM"] : []),
]);

export class FileStorage implements RaftStorage {
  private readonly filePath: string;
  private readonly dirPath: string;
  private readonly fsOps: { open: typeof open; rename: typeof rename; unlink: typeof unlink };
  private writeSeq = 0;
  saveCount = 0;

  constructor(filePath: string, fsOps?: FileStorageFsOps) {
    this.filePath = path.resolve(filePath);
    this.dirPath = path.dirname(this.filePath);
    this.fsOps = {
      open: fsOps?.open ?? open,
      rename: fsOps?.rename ?? rename,
      unlink: fsOps?.unlink ?? unlink,
    };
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

    let fh = await this.fsOps.open(tmpPath, "w", 0o600);
    try {
      await fh.writeFile(payload, "utf8");
      await fh.sync();
    } catch (err) {
      await fh.close().catch(() => {});
      await this.fsOps.unlink(tmpPath).catch(() => {});
      throw err;
    }
    await fh.close();

    try {
      await this.fsOps.rename(tmpPath, this.filePath);
    } catch (err) {
      await this.fsOps.unlink(tmpPath).catch(() => {});
      throw err;
    }

    try {
      const dirFh = await this.fsOps.open(this.dirPath, "r");
      try {
        await dirFh.sync();
      } finally {
        await dirFh.close();
      }
    } catch (err) {
      const code = (err as NodeJS.ErrnoException | null)?.code;
      if (!code || !UNSUPPORTED_DIR_SYNC_CODES.has(code)) {
        throw err;
      }
    }

    this.saveCount += 1;
  }
}
