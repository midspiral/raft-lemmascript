/**
 * Pluggable network transport for Raft nodes:
 *   - `InMemoryTransport` / `InMemoryNetwork`: deterministic in-process router with
 *     programmable partitions, node isolation, and message dropping.
 *   - `HttpTransport`: real `node:http` JSON RPC server & client over TCP sockets
 *     so independent OS processes can run a replicated Raft cluster.
 */

import http from "node:http";
import type { AddressInfo } from "node:net";
import type { RaftMessage } from "./node";

export type MessageHandler = (msg: RaftMessage) => void | Promise<void>;

export interface RaftTransport {
  readonly id: string;
  start(onMessage: MessageHandler): Promise<void>;
  stop(): Promise<void>;
  send(msg: RaftMessage): Promise<void>;
  setPeerAddress?(peerId: string, address: string): void;
}

// ── In-Memory Network with Partitions & Fault Injection ───────

export class InMemoryNetwork {
  private readonly handlers = new Map<string, MessageHandler>();
  private readonly blockedPairs = new Set<string>();
  dropRate = 0;

  register(id: string, handler: MessageHandler): void {
    this.handlers.set(id, handler);
  }

  unregister(id: string): void {
    this.handlers.delete(id);
  }

  block(from: string, to: string): void {
    this.blockedPairs.add(`${from}->${to}`);
  }

  unblock(from: string, to: string): void {
    this.blockedPairs.delete(`${from}->${to}`);
  }

  isolate(id: string): void {
    for (const other of this.handlers.keys()) {
      if (other !== id) {
        this.block(id, other);
        this.block(other, id);
      }
    }
  }

  heal(): void {
    this.blockedPairs.clear();
  }

  isBlocked(from: string, to: string): boolean {
    return this.blockedPairs.has(`${from}->${to}`);
  }

  deliver(msg: RaftMessage): void {
    if (this.isBlocked(msg.from, msg.to)) return;
    if (this.dropRate > 0 && Math.random() < this.dropRate) return;
    const handler = this.handlers.get(msg.to);
    if (!handler) return;
    queueMicrotask(() => {
      void handler(msg);
    });
  }
}

export class InMemoryTransport implements RaftTransport {
  private handler: MessageHandler | null = null;

  constructor(
    readonly id: string,
    private readonly network: InMemoryNetwork,
  ) {}

  async start(onMessage: MessageHandler): Promise<void> {
    this.handler = onMessage;
    this.network.register(this.id, onMessage);
  }

  async stop(): Promise<void> {
    this.handler = null;
    this.network.unregister(this.id);
  }

  async send(msg: RaftMessage): Promise<void> {
    if (!this.handler) return;
    this.network.deliver(msg);
  }
}

// ── Real HTTP/TCP Transport (`node:http`) ─────────────────────

export interface HttpTransportOptions {
  id: string;
  host?: string;
  port?: number;
  peers: Record<string, string>; // peerId -> "http://127.0.0.1:PORT"
  rpcTimeoutMs?: number;
}

export class HttpTransport implements RaftTransport {
  readonly id: string;
  private readonly host: string;
  private readonly requestedPort: number;
  private readonly rpcTimeoutMs: number;
  private readonly peerUrls: Map<string, string>;
  private readonly blockedPeers = new Set<string>();
  private server: http.Server | null = null;
  private boundPort = 0;

  constructor(options: HttpTransportOptions) {
    this.id = options.id;
    this.host = options.host ?? "127.0.0.1";
    this.requestedPort = options.port ?? 0;
    this.rpcTimeoutMs = options.rpcTimeoutMs ?? 400;
    this.peerUrls = new Map(Object.entries(options.peers));
  }

  get address(): string {
    return `http://${this.host}:${this.boundPort}`;
  }

  get port(): number {
    return this.boundPort;
  }

  setPeerAddress(peerId: string, url: string): void {
    this.peerUrls.set(peerId, url);
  }

  blockPeer(peerId: string): void {
    this.blockedPeers.add(peerId);
  }

  unblockPeer(peerId: string): void {
    this.blockedPeers.delete(peerId);
  }

  clearBlocks(): void {
    this.blockedPeers.clear();
  }

  async start(onMessage: MessageHandler): Promise<void> {
    if (this.server) return;
    const srv = http.createServer((req, res) => {
      if (req.method !== "POST" || req.url !== "/raft/rpc") {
        res.writeHead(404);
        res.end();
        return;
      }
      const chunks: Buffer[] = [];
      req.on("data", chunk => chunks.push(chunk as Buffer));
      req.on("end", () => {
        try {
          const msg = JSON.parse(Buffer.concat(chunks).toString("utf8")) as RaftMessage;
          if (!this.blockedPeers.has(msg.from)) {
            void onMessage(msg);
          }
          res.writeHead(204);
          res.end();
        } catch {
          res.writeHead(400);
          res.end();
        }
      });
    });

    await new Promise<void>((resolveListen, rejectListen) => {
      srv.once("error", rejectListen);
      srv.listen(this.requestedPort, this.host, () => {
        srv.removeListener("error", rejectListen);
        const addr = srv.address() as AddressInfo;
        this.boundPort = addr.port;
        this.server = srv;
        resolveListen();
      });
    });
  }

  async stop(): Promise<void> {
    const srv = this.server;
    this.server = null;
    if (!srv) return;
    await new Promise<void>(resolveClose => {
      srv.close(() => resolveClose());
      if (typeof srv.closeAllConnections === "function") {
        srv.closeAllConnections();
      }
    });
  }

  async send(msg: RaftMessage): Promise<void> {
    if (!this.server) return;
    if (this.blockedPeers.has(msg.to)) return;
    const baseUrl = this.peerUrls.get(msg.to);
    if (!baseUrl) return;

    const payload = JSON.stringify(msg);
    const url = new URL("/raft/rpc", baseUrl);

    await new Promise<void>(resolveSend => {
      const req = http.request(
        url,
        {
          method: "POST",
          headers: {
            "content-type": "application/json",
            "content-length": Buffer.byteLength(payload),
          },
          timeout: this.rpcTimeoutMs,
        },
        res => {
          res.resume();
          resolveSend();
        },
      );
      req.on("timeout", () => {
        req.destroy();
        resolveSend();
      });
      req.on("error", () => {
        resolveSend();
      });
      req.end(payload);
    });
  }
}
