/**
 * Runnable Multi-Process Raft Replicated KV Store Node.
 *
 * Example (3 terminals):
 *   npx tsx src/kv-cli.ts --id=s1 --port=7001 --client-port=8001 --peers=s2=http://127.0.0.1:7002,s3=http://127.0.0.1:7003 --data=.data/s1.raft.json
 *   npx tsx src/kv-cli.ts --id=s2 --port=7002 --client-port=8002 --peers=s1=http://127.0.0.1:7001,s3=http://127.0.0.1:7003 --data=.data/s2.raft.json
 *   npx tsx src/kv-cli.ts --id=s3 --port=7003 --client-port=8003 --peers=s1=http://127.0.0.1:7001,s2=http://127.0.0.1:7002 --data=.data/s3.raft.json
 *
 * Client HTTP endpoints:
 *   GET  /status             -> node role, term, commitIndex, snapshotIndex, config
 *   GET  /kv/<key>           -> local state-machine value
 *   PUT  /kv/<key>           -> body = value (proposes set through Raft; 409 if not leader)
 *   DELETE /kv/<key>         -> proposes delete through Raft
 *   POST /cluster/reconfigure -> JSON { "members": ["s2","s3","s4"], "urls": { "s4": "http://..." } }
 */

import http from "node:http";
import { KVStateMachine } from "./kv";
import { RaftServer } from "./server";
import { FileStorage } from "./storage";
import { HttpTransport } from "./transport";

function flag(name: string, fallback?: string): string {
  const prefix = `--${name}=`;
  const hit = process.argv.find(a => a.startsWith(prefix));
  if (hit) return hit.slice(prefix.length);
  if (fallback !== undefined) return fallback;
  throw new Error(`Missing required flag --${name}=...`);
}

function parsePeers(raw: string): Record<string, string> {
  const out: Record<string, string> = {};
  for (const part of raw.split(",").map(s => s.trim()).filter(Boolean)) {
    const eq = part.indexOf("=");
    if (eq <= 0) throw new Error(`Invalid peer entry '${part}' (expected id=url)`);
    out[part.slice(0, eq)] = part.slice(eq + 1);
  }
  return out;
}

async function readBody(req: http.IncomingMessage): Promise<string> {
  const chunks: Buffer[] = [];
  for await (const c of req) chunks.push(c as Buffer);
  return Buffer.concat(chunks).toString("utf8");
}

function hasBoolFlag(name: string): boolean {
  return process.argv.includes(`--${name}`);
}

function intFlag(name: string, fallback?: string): number {
  const raw = flag(name, fallback);
  const val = Number(raw);
  if (!Number.isInteger(val) || val < 0) {
    throw new Error(`Invalid integer value '${raw}' for --${name}`);
  }
  return val;
}

async function main() {
  const id = flag("id");
  const port = intFlag("port");
  const clientPort = intFlag("client-port", String(port + 1000));
  const dataFile = flag("data", `.data/${id}.raft.json`);
  const snapshotThreshold = intFlag("snapshot-threshold", "50");
  const peers = parsePeers(flag("peers", ""));
  const join = hasBoolFlag("join");
  const initialMembersRaw = flag("initial-members", "");
  const initialMembers = join
    ? []
    : initialMembersRaw
      ? initialMembersRaw.split(",").map(s => s.trim()).filter(Boolean)
      : undefined;

  const kv = new KVStateMachine();
  const storage = new FileStorage(dataFile);
  const transport = new HttpTransport({ id, port, peers });
  const raft = new RaftServer({
    id,
    peers: Object.keys(peers),
    initialMembers,
    join,
    storage,
    transport,
    stateMachine: kv,
    tickIntervalMs: 50,
    electionTimeoutMin: 6,
    electionTimeoutMax: 12,
    heartbeatInterval: 2,
    snapshotThreshold,
  });

  await raft.start();

  const clientServer = http.createServer(async (req, res) => {
    try {
      const parsedUrl = new URL(req.url || "/", "http://127.0.0.1");
      const pathname = parsedUrl.pathname;

      if (req.method === "GET" && pathname === "/status") {
        const n = raft.node;
        res.writeHead(200, { "content-type": "application/json" });
        res.end(
          JSON.stringify({
            id: n.id,
            role: n.role,
            term: n.currentTerm,
            leaderId: n.leaderId,
            commitIndex: n.commitIndex,
            lastApplied: n.lastApplied,
            snapshotIndex: n.snapshotIndex,
            logLength: n.log.length,
            config: n.config,
          }),
        );
        return;
      }

      if (pathname.startsWith("/kv/")) {
        let key: string;
        try {
          key = decodeURIComponent(pathname.slice(4));
        } catch {
          res.writeHead(400, { "content-type": "application/json" });
          res.end(JSON.stringify({ error: "Invalid URL encoding in key" }));
          return;
        }
        if (!key) {
          res.writeHead(400, { "content-type": "application/json" });
          res.end(JSON.stringify({ error: "Key must be non-empty" }));
          return;
        }
        if (req.method === "GET") {
          if (!raft.canReadLocalState) {
            res.writeHead(503, { "content-type": "application/json" });
            res.end(
              JSON.stringify({
                error: raft.lastError
                  ? `Node halted: ${raft.lastError.message}`
                  : "Node state machine unavailable (stopped or awaiting snapshot restore)",
              }),
            );
            return;
          }
          const val = raft.readState(sm => (sm as KVStateMachine).get(key));
          if (val === undefined) {
            res.writeHead(404, { "content-type": "application/json" });
            res.end(JSON.stringify({ error: "Not found" }));
          } else {
            res.writeHead(200, { "content-type": "application/json" });
            res.end(JSON.stringify({ key, value: val }));
          }
          return;
        }
        if (req.method === "PUT") {
          const value = await readBody(req);
          const prop = await raft.propose(JSON.stringify({ op: "set", key, value }));
          res.writeHead(prop.ok ? 200 : 409, { "content-type": "application/json" });
          res.end(JSON.stringify(prop));
          return;
        }
        if (req.method === "DELETE") {
          const prop = await raft.propose(JSON.stringify({ op: "del", key }));
          res.writeHead(prop.ok ? 200 : 409, { "content-type": "application/json" });
          res.end(JSON.stringify(prop));
          return;
        }
      }

      if (req.method === "POST" && pathname === "/cluster/peers") {
        let parsed: { urls?: Record<string, string> };
        try {
          parsed = JSON.parse(await readBody(req)) as { urls?: Record<string, string> };
        } catch {
          res.writeHead(400, { "content-type": "application/json" });
          res.end(JSON.stringify({ error: "Invalid JSON body" }));
          return;
        }
        for (const [peerId, peerUrl] of Object.entries(parsed.urls ?? {})) {
          if (typeof peerUrl === "string") {
            transport.setPeerAddress(peerId, peerUrl);
          }
        }
        res.writeHead(200, { "content-type": "application/json" });
        res.end(JSON.stringify({ ok: true }));
        return;
      }

      if (req.method === "POST" && pathname === "/cluster/reconfigure") {
        let parsed: { members?: unknown; urls?: Record<string, string> };
        try {
          parsed = JSON.parse(await readBody(req)) as { members?: unknown; urls?: Record<string, string> };
        } catch {
          res.writeHead(400, { "content-type": "application/json" });
          res.end(JSON.stringify({ error: "Invalid JSON body" }));
          return;
        }
        if (!Array.isArray(parsed.members) || !parsed.members.every(m => typeof m === "string")) {
          res.writeHead(400, { "content-type": "application/json" });
          res.end(JSON.stringify({ error: "Expected 'members' to be an array of node IDs" }));
          return;
        }
        for (const [peerId, peerUrl] of Object.entries(parsed.urls ?? {})) {
          if (typeof peerUrl === "string") {
            transport.setPeerAddress(peerId, peerUrl);
          }
        }
        const cfg = await raft.proposeConfigChange(parsed.members);
        res.writeHead(cfg.ok ? 200 : 409, { "content-type": "application/json" });
        res.end(JSON.stringify(cfg));
        return;
      }

      res.writeHead(404);
      res.end();
    } catch (err) {
      if (!res.headersSent) {
        res.writeHead(500, { "content-type": "application/json" });
        res.end(JSON.stringify({ error: err instanceof Error ? err.message : "Internal server error" }));
      } else {
        res.end();
      }
    }
  });

  clientServer.listen(clientPort, "127.0.0.1", () => {
    console.log(`[raft:${id}] RPC=${transport.address}  Client=http://127.0.0.1:${clientPort}  WAL=${dataFile}`);
  });

  const shutdown = async () => {
    clientServer.close();
    await raft.stop();
    process.exit(0);
  };
  process.on("SIGINT", shutdown);
  process.on("SIGTERM", shutdown);
}

void main();
