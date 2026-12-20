/**
 * Browser- & Node-safe Raft transport interfaces and `InMemoryNetwork`.
 */

import type { RaftMessage } from "./node";

export type MessageHandler = (msg: RaftMessage) => void | Promise<void>;

export interface RaftTransport {
  readonly id: string;
  start(onMessage: MessageHandler): Promise<void>;
  stop(): Promise<void>;
  send(msg: RaftMessage): Promise<void>;
  setPeerAddress?(peerId: string, address: string): void;
}

export type NetworkObserver = (msg: RaftMessage, dropped: boolean) => void;

export class InMemoryNetwork {
  private readonly handlers = new Map<string, MessageHandler>();
  private readonly blockedPairs = new Set<string>();
  private readonly isolatedNodes = new Set<string>();
  dropRate = 0;
  onMessage?: NetworkObserver;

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
    this.isolatedNodes.add(id);
  }

  rejoin(id: string): void {
    this.isolatedNodes.delete(id);
  }

  isIsolated(id: string): boolean {
    return this.isolatedNodes.has(id);
  }

  heal(): void {
    this.blockedPairs.clear();
    this.isolatedNodes.clear();
  }

  isBlocked(from: string, to: string): boolean {
    return (
      this.isolatedNodes.has(from) ||
      this.isolatedNodes.has(to) ||
      this.blockedPairs.has(`${from}->${to}`)
    );
  }

  deliver(msg: RaftMessage): void {
    const blocked = this.isBlocked(msg.from, msg.to) || (this.dropRate > 0 && Math.random() < this.dropRate);
    this.onMessage?.(msg, blocked);
    if (blocked) return;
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
