/**
 * Real HTTP/TCP Transport (`node:http`) + re-exports of browser-safe in-memory transport.
 */

import http from "node:http";
import type { AddressInfo } from "node:net";
import { decodeRaftMessage } from "./codec";
import type { RaftMessage } from "./node";
import type { MessageHandler, RaftTransport } from "./transport-memory";

export * from "./transport-memory";

export interface HttpTransportOptions {
  id: string;
  host?: string;
  port?: number;
  peers: Record<string, string>;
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
      req.on("error", () => {});
      req.on("data", chunk => chunks.push(chunk as Buffer));
      req.on("end", () => {
        try {
          const parsed: unknown = JSON.parse(Buffer.concat(chunks).toString("utf8"));
          const msg = decodeRaftMessage(parsed);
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
