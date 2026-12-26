import { useEffect, useRef, useState } from "react";
import { KVStateMachine } from "./kv";
import { decodeEntryConfig, entryKind, type RaftMessage } from "./node";
import { RaftServer } from "./server";
import { MemoryStorage, type RaftLogEntry } from "./storage-memory";
import { InMemoryNetwork, InMemoryTransport } from "./transport-memory";

interface ManagedNode {
  id: string;
  storage: MemoryStorage;
  kv: KVStateMachine;
  server: RaftServer;
  crashed: boolean;
  /** Immutable bootstrap voting set for this node (`["s1","s2","s3"]` for initial nodes, `[]` for joiners). */
  initialMembers: string[];
}

interface EventItem {
  id: number;
  ts: string;
  kind: "info" | "ok" | "warn" | "err";
  text: string;
}

interface NodeView {
  id: string;
  crashed: boolean;
  isolated: boolean;
  role: string;
  term: number;
  leaderId: string | null;
  commitIndex: number;
  lastApplied: number;
  snapshotIndex: number;
  snapshotTerm: number;
  configText: string;
  inJoint: boolean;
  storageSaves: number;
  log: { index: number; term: number; label: string; isConfig: boolean; committed: boolean }[];
  kvEntries: [string, string][];
}

function formatConfig(cfg: { oldMembers: string[]; newMembers: string[]; inJoint: boolean }): string {
  if (cfg.oldMembers.length === 0 && !cfg.inJoint) {
    return "[joining]";
  }
  if (cfg.inJoint) {
    return `JOINT [${cfg.oldMembers.join(",")}] ∩ [${cfg.newMembers.join(",")}]`;
  }
  return `[${cfg.oldMembers.join(",")}]`;
}

function shortCmd(entry: RaftLogEntry): { label: string; isConfig: boolean } {
  const kind = entryKind(entry);
  if (kind === "noop") {
    return { label: "NOOP", isConfig: true };
  }
  const cfg = decodeEntryConfig(entry);
  if (cfg) {
    return {
      label: cfg.inJoint ? `CFG_JOINT(${cfg.newMembers.join(",")})` : `CFG_NEW(${cfg.oldMembers.join(",")})`,
      isConfig: true,
    };
  }
  try {
    const parsed = JSON.parse(entry.command) as { op: string; key?: string; value?: string };
    if (parsed.op === "set") return { label: `${parsed.key}=${parsed.value}`, isConfig: false };
    if (parsed.op === "del") return { label: `del ${parsed.key}`, isConfig: false };
    if (parsed.op === "cas") return { label: `cas ${parsed.key}→${parsed.value}`, isConfig: false };
  } catch {
    // fall through
  }
  return { label: entry.command, isConfig: false };
}

export function LiveClusterDemo() {
  const netRef = useRef<InMemoryNetwork | null>(null);
  const nodesRef = useRef<Map<string, ManagedNode>>(new Map());
  const bootGenRef = useRef(0);
  const eventSeqRef = useRef(0);
  const burstSeqRef = useRef(1);

  const [nodeViews, setNodeViews] = useState<NodeView[]>([]);
  const [events, setEvents] = useState<EventItem[]>([]);
  const [keyInput, setKeyInput] = useState("theme");
  const [valInput, setValInput] = useState("verified");
  const [snapshotThreshold, setSnapshotThreshold] = useState(5);
  const [rpcCounts, setRpcCounts] = useState({ rv: 0, ae: 0, snap: 0, dropped: 0 });
  const rpcCountsRef = useRef({ rv: 0, ae: 0, snap: 0, dropped: 0 });

  function pushEvent(kind: EventItem["kind"], text: string) {
    const now = new Date();
    const ts = now.toTimeString().slice(0, 8);
    setEvents(prev => [{ id: ++eventSeqRef.current, ts, kind, text }, ...prev].slice(0, 40));
  }

  function refreshSnapshot() {
    const net = netRef.current;
    if (!net) return;
    const views: NodeView[] = [];
    for (const m of nodesRef.current.values()) {
      const n = m.server.isRunning ? m.server.node : null;
      const log = n
        ? n.log.map((e, i) => {
            const idx = n.snapshotIndex + i + 1;
            const { label, isConfig } = shortCmd(e);
            return { index: idx, term: e.term, label, isConfig, committed: idx <= n.commitIndex };
          })
        : [];
      views.push({
        id: m.id,
        crashed: m.crashed,
        isolated: net.isIsolated(m.id),
        role: n ? n.role : "crashed",
        term: n ? n.currentTerm : 0,
        leaderId: n ? n.leaderId : null,
        commitIndex: n ? n.commitIndex : 0,
        lastApplied: n ? n.lastApplied : 0,
        snapshotIndex: n ? n.snapshotIndex : 0,
        snapshotTerm: n ? n.snapshotTerm : 0,
        configText: n ? formatConfig(n.config) : "offline",
        inJoint: n ? n.config.inJoint : false,
        storageSaves: m.storage.saveCount,
        log,
        kvEntries: Object.entries(m.kv.entries()),
      });
    }
    setNodeViews(views);
    setRpcCounts({ ...rpcCountsRef.current });
  }

  async function spawnNode(
    id: string,
    initialMembers: string[],
    existingStorage?: MemoryStorage,
    snapThresh = snapshotThreshold,
    net = netRef.current!,
    expectedGen = bootGenRef.current,
  ) {
    const storage = existingStorage ?? new MemoryStorage();
    const kv = new KVStateMachine();
    const transport = new InMemoryTransport(id, net);
    const server = new RaftServer({
      id,
      initialMembers,
      storage,
      transport,
      stateMachine: kv,
      tickIntervalMs: 35,
      electionTimeoutMin: 6,
      electionTimeoutMax: 12,
      heartbeatInterval: 2,
      snapshotThreshold: snapThresh,
    });
    const managed: ManagedNode = {
      id,
      storage,
      kv,
      server,
      crashed: false,
      initialMembers: [...initialMembers],
    };
    await server.start();
    if (expectedGen !== bootGenRef.current) {
      await server.stop();
      return managed;
    }
    nodesRef.current.set(id, managed);
    return managed;
  }

  async function bootCluster(snapThresh = snapshotThreshold) {
    const gen = ++bootGenRef.current;
    // Stop any previous servers
    const prevNodes = [...nodesRef.current.values()];
    nodesRef.current.clear();
    await Promise.all(prevNodes.map(m => m.server.stop()));
    if (gen !== bootGenRef.current) return;

    rpcCountsRef.current = { rv: 0, ae: 0, snap: 0, dropped: 0 };
    burstSeqRef.current = 1;

    const net = new InMemoryNetwork();
    net.onMessage = (msg: RaftMessage, dropped: boolean) => {
      if (gen !== bootGenRef.current) return;
      if (dropped) {
        rpcCountsRef.current.dropped += 1;
        return;
      }
      if (msg.type === "RequestVoteReq" || msg.type === "RequestVoteResp") {
        rpcCountsRef.current.rv += 1;
      } else if (msg.type === "AppendEntriesReq" || msg.type === "AppendEntriesResp") {
        rpcCountsRef.current.ae += 1;
      } else if (msg.type === "InstallSnapshotReq" || msg.type === "InstallSnapshotResp") {
        rpcCountsRef.current.snap += 1;
        if (msg.type === "InstallSnapshotReq") {
          pushEvent("ok", `§7 InstallSnapshot ${msg.from} → ${msg.to} (lastIncludedIdx=${msg.lastIncludedIndex}, term=${msg.lastIncludedTerm})`);
        }
      }
    };
    netRef.current = net;

    const bootstrapMembers = ["s1", "s2", "s3"];
    await Promise.all([
      spawnNode("s1", bootstrapMembers, undefined, snapThresh, net, gen),
      spawnNode("s2", bootstrapMembers, undefined, snapThresh, net, gen),
      spawnNode("s3", bootstrapMembers, undefined, snapThresh, net, gen),
    ]);
    if (gen !== bootGenRef.current) return;
    pushEvent("info", `Booted 3-node Raft cluster {s1, s2, s3} (auto-snapshot threshold = ${snapThresh})`);
    refreshSnapshot();
  }

  useEffect(() => {
    void bootCluster(snapshotThreshold);
    const poll = setInterval(refreshSnapshot, 120);
    return () => {
      bootGenRef.current += 1;
      clearInterval(poll);
      const active = [...nodesRef.current.values()];
      nodesRef.current.clear();
      void Promise.all(active.map(m => m.server.stop()));
    };
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, []);

  function currentLeader(): ManagedNode | undefined {
    const running = [...nodesRef.current.values()].filter(m => !m.crashed && m.server.isRunning && m.server.node.role === "leader");
    if (running.length === 0) return undefined;
    return running.sort((a, b) => b.server.node.currentTerm - a.server.node.currentTerm)[0];
  }

  async function submitKV(op: "set" | "del", k = keyInput.trim(), v = valInput.trim(), targetId?: string) {
    if (!k) return;
    const target = targetId ? nodesRef.current.get(targetId) : currentLeader();
    if (!target || target.crashed) {
      pushEvent("warn", `No active leader available for ${op.toUpperCase()} ${k}`);
      return;
    }
    const cmd = op === "set" ? JSON.stringify({ op: "set", key: k, value: v }) : JSON.stringify({ op: "del", key: k });
    const res = await target.server.propose(cmd, 1200);
    if (res.ok) {
      pushEvent("ok", `Committed #${res.index} on ${target.id}: ${op === "set" ? `${k} = "${v}"` : `DEL ${k}`}`);
    } else {
      pushEvent("err", `Rejected on ${target.id} (${res.error ?? "failed"}${res.leaderId ? `, leader=${res.leaderId}` : ""})`);
    }
    refreshSnapshot();
  }

  async function burstWrites() {
    const leader = currentLeader();
    if (!leader) {
      pushEvent("warn", "Wait for a leader before running a write burst.");
      return;
    }
    pushEvent("info", `Bursting 6 KV writes to ${leader.id} to trigger §7 log compaction...`);
    for (let i = 0; i < 6; i++) {
      const n = burstSeqRef.current++;
      const l = currentLeader();
      if (!l) break;
      await l.server.propose(JSON.stringify({ op: "set", key: `item_${n}`, value: `v${n}` }), 1200);
    }
    pushEvent("ok", "Burst finished — inspect snapshotIndex & compacted logs across nodes.");
    refreshSnapshot();
  }

  async function toggleCrash(id: string) {
    const m = nodesRef.current.get(id);
    if (!m) return;
    if (!m.crashed) {
      m.crashed = true;
      await m.server.stop();
      pushEvent("warn", `CRASHED ${id} (volatile state wiped; durable MemoryStorage preserved with ${m.storage.saveCount} saves)`);
    } else {
      await spawnNode(id, m.initialMembers, m.storage, snapshotThreshold, netRef.current!, bootGenRef.current);
      pushEvent("ok", `RESTARTED ${id} strictly from persisted storage — catching up via AppendEntries / InstallSnapshot`);
    }
    refreshSnapshot();
  }

  function toggleIsolate(id: string) {
    const net = netRef.current;
    if (!net) return;
    if (net.isIsolated(id)) {
      net.rejoin(id);
      pushEvent("ok", `HEALED partition for ${id}`);
    } else {
      net.isolate(id);
      pushEvent("warn", `ISOLATED ${id} (all inbound & outbound RPCs dropped)`);
    }
    refreshSnapshot();
  }

  function healAll() {
    netRef.current?.heal();
    pushEvent("ok", "Healed all network partitions.");
    refreshSnapshot();
  }

  async function reconfigureTo(targetMembers: string[]) {
    const leader = currentLeader();
    if (!leader) {
      pushEvent("warn", "No leader elected to propose §6 configuration change.");
      return;
    }
    // Spawn any brand-new nodes as non-voting joiners (`initialMembers: []`) so they cannot
    // form a disjoint majority before receiving `C_old,new` / `C_new` from the leader!
    for (const id of targetMembers) {
      if (!nodesRef.current.has(id)) {
        await spawnNode(id, [], undefined, snapshotThreshold, netRef.current!, bootGenRef.current);
        pushEvent("info", `Started brand-new non-voting joining node ${id} (empty log) ready to join via §6 Joint Consensus`);
      }
    }
    const res = await leader.server.proposeConfigChange(targetMembers);
    if (res.ok) {
      pushEvent(
        "ok",
        `§6 Proposed Joint Consensus on ${leader.id}: ${formatConfig(res.config!)} → auto-advances to [${targetMembers.join(",")}] once committed`,
      );
    } else {
      pushEvent("err", `Config change rejected: ${res.reason}`);
    }
    refreshSnapshot();
  }

  const leaderView = nodeViews
    .filter(n => !n.crashed && n.role === "leader")
    .sort((a, b) => b.term - a.term)[0];
  const hasS4 = nodeViews.some(n => n.id === "s4");

  return (
    <div>
      <section className="controls">
        <div className="kv-form">
          <input
            aria-label="KV key"
            value={keyInput}
            onChange={e => setKeyInput(e.target.value)}
            placeholder="key"
          />
          <input
            aria-label="KV value"
            value={valInput}
            onChange={e => setValInput(e.target.value)}
            placeholder="value"
          />
          <button className="primary" onClick={() => void submitKV("set")}>
            PUT to Leader {leaderView ? `(${leaderView.id.toUpperCase()})` : ""}
          </button>
          <button onClick={() => void submitKV("del")}>DEL</button>
          <button onClick={() => void burstWrites()}>Burst +6 Writes (§7 Snapshot)</button>
        </div>

        <div style={{ flex: 1 }} />

        <button onClick={() => void reconfigureTo(["s2", "s3", "s4"])} disabled={hasS4 && nodeViews.some(n => n.id === "s4" && n.configText === "[s2,s3,s4]")}>
          §6 Reconfigure → &#123;s2,s3,s4&#125;
        </button>
        <button onClick={() => void reconfigureTo(["s1", "s2", "s3", "s4", "s5"])}>
          §6 Scale → 5 Nodes
        </button>
        <button onClick={healAll}>Heal All Partitions</button>
        <button onClick={() => void bootCluster(snapshotThreshold)}>Reset Cluster</button>
      </section>

      <div className="stats-bar">
        <span>Leader: <strong>{leaderView ? leaderView.id.toUpperCase() : "electing..."}</strong></span>
        <span>RequestVote RPCs: <strong>{rpcCounts.rv}</strong></span>
        <span>AppendEntries RPCs: <strong>{rpcCounts.ae}</strong></span>
        <span>InstallSnapshot RPCs: <strong>{rpcCounts.snap}</strong></span>
        <span>Partition-Dropped: <strong>{rpcCounts.dropped}</strong></span>
        <label style={{ display: "inline-flex", alignItems: "center", gap: 6 }}>
          Auto-snapshot every
          <select
            value={snapshotThreshold}
            onChange={e => {
              const v = Number(e.target.value);
              setSnapshotThreshold(v);
              void bootCluster(v);
            }}
          >
            <option value={5}>5 entries</option>
            <option value={10}>10 entries</option>
            <option value={0}>off</option>
          </select>
        </label>
      </div>

      <main className="grid-main">
        <section className="panel">
          <h2>Live RaftServer Nodes (Real Timers, Persistence, Snapshots &amp; Joint Consensus)</h2>
          <div className="nodes">
            {nodeViews.map(n => (
              <div
                key={n.id}
                className={`node-card ${n.crashed ? "crashed" : n.role} ${n.isolated ? "isolated" : ""}`}
              >
                <div className="node-top">
                  <div className="node-id">
                    <span>{n.id.toUpperCase()}</span>
                    <span className={`role-pill ${n.crashed ? "crashed" : n.role}`}>
                      {n.crashed ? "crashed" : n.role}
                    </span>
                    {n.isolated && <span className="role-pill isolated">partitioned</span>}
                    {n.inJoint && <span className="role-pill candidate">joint cfg</span>}
                  </div>
                  <div className="node-meta">
                    <span>term: <strong>{n.term}</strong></span>
                    <span>commit: <strong>{n.commitIndex}</strong></span>
                    <span>snap: <strong>#{n.snapshotIndex}</strong></span>
                    <span>cfg: <code>{n.configText}</code></span>
                    <span>wal saves: <strong>{n.storageSaves}</strong></span>
                  </div>
                </div>

                <div className="log-strip">
                  {n.snapshotIndex > 0 && (
                    <div className="log-entry snapshot" title="Compacted into snapshot">
                      <span className="log-idx">SNAP</span>
                      <span className="log-term">1..#{n.snapshotIndex}</span>
                      <span className="log-cmd">(t{n.snapshotTerm})</span>
                    </div>
                  )}
                  {n.log.length === 0 ? (
                    <span className="log-empty">
                      {n.crashed ? "process stopped" : n.snapshotIndex > 0 ? "suffix empty (all compacted)" : "empty log []"}
                    </span>
                  ) : (
                    n.log.slice(-8).map(entry => (
                      <div
                        key={entry.index}
                        className={`log-entry ${entry.committed ? "committed" : ""} ${entry.isConfig ? "cfg" : ""}`}
                      >
                        <span className="log-idx">#{entry.index}</span>
                        <span className="log-term">t{entry.term}</span>
                        <span className="log-cmd">{entry.label}</span>
                      </div>
                    ))
                  )}
                </div>

                <div className="kv-strip">
                  <span className="kv-label">KV State:</span>
                  {n.kvEntries.length === 0 ? (
                    <span className="log-empty">&#123;&#125;</span>
                  ) : (
                    n.kvEntries.slice(0, 8).map(([k, v]) => (
                      <code key={k} className="kv-chip">
                        {k}={v}
                      </code>
                    ))
                  )}
                  {n.kvEntries.length > 8 && (
                    <span className="log-empty">+{n.kvEntries.length - 8} more</span>
                  )}
                </div>

                <div className="node-actions">
                  <button onClick={() => void toggleCrash(n.id)}>
                    {n.crashed ? "Restart from WAL" : "Kill / Crash"}
                  </button>
                  <button onClick={() => toggleIsolate(n.id)} disabled={n.crashed}>
                    {n.isolated ? "Rejoin Network" : "Isolate Partition"}
                  </button>
                  <button
                    disabled={n.crashed}
                    onClick={() => void submitKV("set", `from_${n.id}`, `t${n.term}`, n.id)}
                  >
                    Propose Here
                  </button>
                </div>
              </div>
            ))}
          </div>
        </section>

        <section className="panel">
          <h2>Live Cluster Event Stream</h2>
          <p style={{ marginTop: 0, color: "var(--muted)", fontSize: "0.84rem" }}>
            Try: <strong>Burst +6 Writes</strong> (triggers §7 snapshot compaction),{" "}
            <strong>Kill</strong> the leader (automatic failover),{" "}
            <strong>Isolate</strong> the leader and click <em>Propose Here</em> (minority rejects), or{" "}
            <strong>§6 Reconfigure → &#123;s2,s3,s4&#125;</strong> (joint consensus +{" "}
            <code>InstallSnapshot</code> to brand-new <code>s4</code>).
          </p>
          <div className="event-feed">
            {events.map(ev => (
              <div key={ev.id} className={`event-row ${ev.kind}`}>
                <span className="event-ts">{ev.ts}</span>
                <span>{ev.text}</span>
              </div>
            ))}
          </div>
        </section>
      </main>
    </div>
  );
}
