import { useEffect, useRef, useState } from "react";
import { KVStateMachine } from "./kv";
import { decodeEntryConfig, entryKind, type RaftMessage } from "./node";
import { isJointQuorum } from "./raft";
import { RaftServer } from "./server";
import { MemoryStorage, type RaftLogEntry } from "./storage-memory";
import { InMemoryNetwork, InMemoryTransport } from "./transport-memory";

interface ManagedNode {
  id: string;
  storage: MemoryStorage;
  kv: KVStateMachine;
  server: RaftServer;
  crashed: boolean;
  initialMembers: string[];
}

interface EventItem {
  id: number;
  ts: string;
  kind: "info" | "ok" | "warn" | "err";
  text: string;
}

interface FlashNote {
  kind: "info" | "ok" | "warn" | "fail";
  text: string;
}

interface NodeView {
  id: string;
  crashed: boolean;
  isolated: boolean;
  role: string;
  joining: boolean;
  term: number;
  leaderId: string | null;
  commitIndex: number;
  lastApplied: number;
  snapshotIndex: number;
  snapshotTerm: number;
  configText: string;
  inJoint: boolean;
  storageSaves: number;
  log: { index: number; term: number; label: string; kind: "command" | "config" | "noop"; committed: boolean }[];
  kvEntries: [string, string][];
}

function formatConfig(cfg: { oldMembers: string[]; newMembers: string[]; inJoint: boolean }): string {
  if (cfg.oldMembers.length === 0 && !cfg.inJoint) {
    return "non-voter";
  }
  if (cfg.inJoint) {
    return `[${cfg.oldMembers.join(",")}] ∩ [${cfg.newMembers.join(",")}]`;
  }
  return `[${cfg.oldMembers.join(",")}]`;
}

function shortCmd(entry: RaftLogEntry): { label: string; kind: "command" | "config" | "noop" } {
  const kind = entryKind(entry);
  if (kind === "noop") {
    return { label: "barrier", kind: "noop" };
  }
  const cfg = decodeEntryConfig(entry);
  if (cfg) {
    return {
      label: cfg.inJoint ? `C_joint(${cfg.newMembers.join(",")})` : `C_new(${cfg.oldMembers.join(",")})`,
      kind: "config",
    };
  }
  try {
    const parsed = JSON.parse(entry.command) as { op: string; key?: string; value?: string };
    if (parsed.op === "set") return { label: `${parsed.key}=${parsed.value}`, kind: "command" };
    if (parsed.op === "del") return { label: `del ${parsed.key}`, kind: "command" };
    if (parsed.op === "cas") return { label: `cas ${parsed.key}→${parsed.value}`, kind: "command" };
  } catch {
    // fall through
  }
  return { label: entry.command, kind: "command" };
}

export function LiveClusterDemo() {
  const netRef = useRef<InMemoryNetwork | null>(null);
  const nodesRef = useRef<Map<string, ManagedNode>>(new Map());
  const bootGenRef = useRef(0);
  const eventSeqRef = useRef(0);
  const burstSeqRef = useRef(1);

  const [nodeViews, setNodeViews] = useState<NodeView[]>([]);
  const [events, setEvents] = useState<EventItem[]>([]);
  const [flash, setFlash] = useState<FlashNote>({
    kind: "info",
    text: "3 real async RaftServer nodes are running in your browser. Write a key, kill the leader, partition the network, or expand to 5 nodes to watch consensus recover.",
  });
  const [keyInput, setKeyInput] = useState("theme");
  const [valInput, setValInput] = useState("paper");
  const [snapshotThreshold, setSnapshotThreshold] = useState(5);
  const [stats, setStats] = useState({ elections: 0, snapshots: 0, dropped: 0 });
  const statsRef = useRef({ elections: 0, snapshots: 0, dropped: 0 });

  function pushEvent(kind: EventItem["kind"], text: string) {
    const ts = new Date().toTimeString().slice(0, 8);
    setEvents(prev => [{ id: ++eventSeqRef.current, ts, kind, text }, ...prev].slice(0, 30));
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
            const { label, kind } = shortCmd(e);
            return { index: idx, term: e.term, label, kind, committed: idx <= n.commitIndex };
          })
        : [];
      const joining = n !== null && n.config.oldMembers.length === 0 && !n.config.inJoint;
      views.push({
        id: m.id,
        crashed: m.crashed,
        isolated: net.isIsolated(m.id),
        role: n ? n.role : "crashed",
        joining,
        term: n ? n.currentTerm : 0,
        leaderId: n ? n.leaderId : null,
        commitIndex: n ? n.commitIndex : 0,
        lastApplied: n ? n.lastApplied : 0,
        snapshotIndex: n ? n.snapshotIndex : 0,
        snapshotTerm: n ? n.snapshotTerm : 0,
        configText: n ? formatConfig(n.config) : "stopped",
        inJoint: n ? n.config.inJoint : false,
        storageSaves: m.storage.saveCount,
        log,
        kvEntries: Object.entries(m.kv.entries()),
      });
    }
    setNodeViews(views);
    setStats({ ...statsRef.current });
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
      // Calmer real-time cadence so state changes are easy to follow
      tickIntervalMs: 70,
      electionTimeoutMin: 6,
      electionTimeoutMax: 12,
      heartbeatInterval: 3,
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
    const prevNodes = [...nodesRef.current.values()];
    nodesRef.current.clear();
    await Promise.all(prevNodes.map(m => m.server.stop()));
    if (gen !== bootGenRef.current) return;

    statsRef.current = { elections: 0, snapshots: 0, dropped: 0 };
    burstSeqRef.current = 1;

    const net = new InMemoryNetwork();
    net.onMessage = (msg: RaftMessage, dropped: boolean) => {
      if (gen !== bootGenRef.current) return;
      if (dropped) {
        statsRef.current.dropped += 1;
        return;
      }
      if (msg.type === "RequestVoteReq") {
        statsRef.current.elections += 1;
      } else if (msg.type === "InstallSnapshotReq") {
        statsRef.current.snapshots += 1;
        pushEvent(
          "ok",
          `Snapshot sent ${msg.from.toUpperCase()} → ${msg.to.toUpperCase()} (compacted through #${msg.lastIncludedIndex}, term ${msg.lastIncludedTerm}).`,
        );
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

    setEvents([]);
    pushEvent("info", `Started 3-node cluster {S1, S2, S3} (auto-snapshot every ${snapThresh === 0 ? "off" : `${snapThresh} entries`}).`);
    setFlash({
      kind: "info",
      text: "Cluster booted. Try writing a key, killing the leader, partitioning the leader, or expanding to 5 nodes.",
    });
    refreshSnapshot();
  }

  useEffect(() => {
    void bootCluster(snapshotThreshold);
    const poll = setInterval(refreshSnapshot, 140);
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
    const running = [...nodesRef.current.values()].filter(
      m => !m.crashed && m.server.isRunning && m.server.node.role === "leader",
    );
    if (running.length === 0) return undefined;
    return running.sort((a, b) => b.server.node.currentTerm - a.server.node.currentTerm)[0];
  }

  function hasOnlineVotingQuorum(): boolean {
    const net = netRef.current;
    const all = [...nodesRef.current.values()];
    const active = all.filter(m => !m.crashed && m.server.isRunning);
    const refNode =
      currentLeader() ??
      active
        .filter(m => m.server.node.config.oldMembers.length > 0)
        .sort((a, b) => b.server.node.lastConfigIndex - a.server.node.lastConfigIndex)[0];
    const cfg = refNode?.server.node.config ?? {
      oldMembers: ["s1", "s2", "s3"],
      newMembers: ["s1", "s2", "s3"],
      inJoint: false,
    };
    if (cfg.oldMembers.length === 0) return false;
    const reachable = new Set(
      all
        .filter(m => !m.crashed && m.server.isRunning && !(net?.isIsolated(m.id) ?? false))
        .map(m => m.id),
    );
    const oldOnline = cfg.oldMembers.filter(id => reachable.has(id)).length;
    const newOnline = cfg.newMembers.filter(id => reachable.has(id)).length;
    return isJointQuorum(oldOnline, cfg.oldMembers.length, newOnline, cfg.newMembers.length, cfg.inJoint);
  }

  function maxSnapshotIndex(): number {
    let maxSnap = 0;
    for (const m of nodesRef.current.values()) {
      if (!m.crashed && m.server.isRunning) {
        maxSnap = Math.max(maxSnap, m.server.node.snapshotIndex);
      }
    }
    return maxSnap;
  }

  async function submitKV(op: "set" | "del", k = keyInput.trim(), v = valInput.trim(), targetId?: string) {
    if (!k) return;
    const target = targetId ? nodesRef.current.get(targetId) : currentLeader();
    if (!target || target.crashed) {
      setFlash({ kind: "warn", text: "No active leader yet—wait a moment for election to finish." });
      return;
    }
    const cmd =
      op === "set"
        ? JSON.stringify({ op: "set", key: k, value: v })
        : JSON.stringify({ op: "del", key: k });
    const res = await target.server.propose(cmd, 1200);
    if (res.ok) {
      const msg =
        op === "set"
          ? `Committed #${res.index} on ${target.id.toUpperCase()}: ${k} = "${v}" (replicated to a majority).`
          : `Committed #${res.index} on ${target.id.toUpperCase()}: deleted "${k}".`;
      pushEvent("ok", msg);
      setFlash({ kind: "ok", text: msg });
    } else if (res.error && /timed out/i.test(res.error)) {
      const msg = `Write to ${target.id.toUpperCase()} timed out waiting for quorum — outcome unknown (still in ${target.id.toUpperCase()}'s log and may commit if quorum recovers).`;
      pushEvent("warn", msg);
      setFlash({ kind: "warn", text: msg });
    } else {
      const hint = res.leaderId ? ` (redirect to ${res.leaderId.toUpperCase()})` : "";
      const msg = `Write to ${target.id.toUpperCase()} rejected: ${res.error ?? "failed"}${hint}.`;
      pushEvent("err", msg);
      setFlash({ kind: "fail", text: msg });
    }
    refreshSnapshot();
  }

  async function burstWrites() {
    const leader = currentLeader();
    if (!leader) {
      setFlash({ kind: "warn", text: "Wait for a leader before running a write burst." });
      return;
    }
    const beforeSnap = maxSnapshotIndex();
    pushEvent("info", `Writing 6 keys to ${leader.id.toUpperCase()}...`);
    let committed = 0;
    for (let i = 0; i < 6; i++) {
      const n = burstSeqRef.current++;
      const l = currentLeader();
      if (!l) break;
      const res = await l.server.propose(JSON.stringify({ op: "set", key: `k${n}`, value: `v${n}` }), 1400);
      if (res.ok) committed += 1;
    }
    const afterSnap = maxSnapshotIndex();
    if (committed === 0) {
      const msg = "No writes committed (quorum unavailable or leader stepped down).";
      pushEvent("warn", msg);
      setFlash({ kind: "warn", text: msg });
    } else {
      const msg =
        afterSnap > beforeSnap
          ? `Committed ${committed}/6 writes—nodes compacted entries through #${afterSnap} into a blue SNAP snapshot.`
          : snapshotThreshold > 0
            ? `Committed ${committed}/6 writes (snapshot threshold is ${snapshotThreshold}; write more to trigger compaction).`
            : `Committed ${committed}/6 writes (auto-snapshot is off).`;
      pushEvent("ok", msg);
      setFlash({ kind: "ok", text: msg });
    }
    refreshSnapshot();
  }

  async function toggleCrash(id: string) {
    const m = nodesRef.current.get(id);
    if (!m) return;
    if (!m.crashed) {
      m.crashed = true;
      await m.server.stop();
      const quorumAlive = hasOnlineVotingQuorum();
      const msg = quorumAlive
        ? `Crashed ${id.toUpperCase()} (memory wiped; ${m.storage.saveCount} WAL saves preserved). Remaining online voters still form a quorum.`
        : `Crashed ${id.toUpperCase()} (memory wiped; ${m.storage.saveCount} WAL saves preserved). Quorum lost—restart a crashed node to resume commits.`;
      pushEvent("warn", msg);
      setFlash({ kind: "warn", text: msg });
    } else {
      await spawnNode(id, m.initialMembers, m.storage, snapshotThreshold, netRef.current!, bootGenRef.current);
      const msg = `Restarted ${id.toUpperCase()} strictly from its persisted WAL—catching up automatically.`;
      pushEvent("ok", msg);
      setFlash({ kind: "ok", text: msg });
    }
    refreshSnapshot();
  }

  function toggleIsolate(id: string) {
    const net = netRef.current;
    if (!net) return;
    if (net.isIsolated(id)) {
      net.rejoin(id);
      const msg = `Rejoined ${id.toUpperCase()} to the network—reconciling logs with the current leader.`;
      pushEvent("ok", msg);
      setFlash({ kind: "ok", text: msg });
    } else {
      net.isolate(id);
      const msg = `Partitioned ${id.toUpperCase()} (all RPCs dropped). Try clicking "Write Here" on ${id.toUpperCase()} to see that an isolated minority cannot commit.`;
      pushEvent("warn", msg);
      setFlash({ kind: "warn", text: msg });
    }
    refreshSnapshot();
  }

  function healAll() {
    netRef.current?.heal();
    pushEvent("ok", "Healed all network partitions.");
    setFlash({ kind: "ok", text: "All network partitions healed—stale nodes will step down and catch up." });
    refreshSnapshot();
  }

  async function reconfigureTo(targetMembers: string[]) {
    const leader = currentLeader();
    if (!leader) {
      setFlash({ kind: "warn", text: "No active leader to initiate a membership change." });
      return;
    }
    for (const id of targetMembers) {
      if (!nodesRef.current.has(id)) {
        await spawnNode(id, [], undefined, snapshotThreshold, netRef.current!, bootGenRef.current);
        pushEvent(
          "info",
          `Started ${id.toUpperCase()} as a non-voting joiner (cannot cause split brain before C_old,new).`,
        );
      }
    }
    const res = await leader.server.proposeConfigChange(targetMembers);
    if (res.ok) {
      const msg = `Started §6 Joint Consensus on ${leader.id.toUpperCase()}: ${formatConfig(res.config!)} → auto-advances to [${targetMembers.join(",")}] once committed.`;
      pushEvent("ok", msg);
      setFlash({ kind: "ok", text: msg });
    } else {
      const msg = `Membership change rejected: ${res.reason}`;
      pushEvent("err", msg);
      setFlash({ kind: "fail", text: msg });
    }
    refreshSnapshot();
  }

  const leaderView = nodeViews
    .filter(n => !n.crashed && n.role === "leader")
    .sort((a, b) => b.term - a.term)[0];
  const maxTerm = nodeViews.reduce((acc, n) => Math.max(acc, n.term), 0);
  const onlineCount = nodeViews.filter(n => !n.crashed && !n.isolated).length;
  const anyIsolated = nodeViews.some(n => n.isolated);
  const alreadySwapped = nodeViews.some(n => n.id === "s4" && n.configText === "[s2,s3,s4]");

  return (
    <div>
      <div className={`callout ${flash.kind}`}>{flash.text}</div>

      <section className="live-toolbar" aria-label="Live cluster controls">
        <div className="control-group">
          <div className="field">
            <label htmlFor="kv-key">Key</label>
            <input
              id="kv-key"
              value={keyInput}
              onChange={e => setKeyInput(e.target.value)}
              placeholder="key"
            />
          </div>
          <div className="field">
            <label htmlFor="kv-val">Value</label>
            <input
              id="kv-val"
              value={valInput}
              onChange={e => setValInput(e.target.value)}
              placeholder="value"
            />
          </div>
          <button className="primary" onClick={() => void submitKV("set")}>
            Write {leaderView ? `→ ${leaderView.id.toUpperCase()}` : ""}
          </button>
          <button onClick={() => void submitKV("del")}>Delete</button>
          <button onClick={() => void burstWrites()}>Burst 6 Writes</button>
        </div>

        <div className="control-group right">
          <button
            className="danger"
            disabled={!leaderView}
            onClick={() => leaderView && void toggleCrash(leaderView.id)}
          >
            Kill Leader
          </button>
          <button
            disabled={!leaderView && !anyIsolated}
            onClick={() => (anyIsolated ? healAll() : leaderView && toggleIsolate(leaderView.id))}
          >
            {anyIsolated ? "Heal Partition" : "Partition Leader"}
          </button>
          <button onClick={() => void reconfigureTo(["s2", "s3", "s4"])} disabled={alreadySwapped}>
            Swap → &#123;s2,s3,s4&#125;
          </button>
          <button onClick={() => void reconfigureTo(["s1", "s2", "s3", "s4", "s5"])}>
            Expand → 5 Nodes
          </button>
          <button className="subtle" onClick={() => void bootCluster(snapshotThreshold)}>
            Reset
          </button>
        </div>
      </section>

      <div className="telemetry-bar">
        <div className="telemetry-items">
          <span>
            Leader: <strong>{leaderView ? leaderView.id.toUpperCase() : "electing…"}</strong>
          </span>
          <span>
            Term: <strong>{maxTerm}</strong>
          </span>
          <span>
            Reachable: <strong>{onlineCount}/{nodeViews.length}</strong>
          </span>
          <span>
            Vote RPCs: <strong>{stats.elections}</strong>
          </span>
          <span>
            Snapshots Sent: <strong>{stats.snapshots}</strong>
          </span>
          <span>
            Dropped: <strong>{stats.dropped}</strong>
          </span>
        </div>

        <label className="telemetry-setting">
          Auto-snapshot:
          <select
            value={snapshotThreshold}
            onChange={e => {
              const v = Number(e.target.value);
              setSnapshotThreshold(v);
              void bootCluster(v);
            }}
          >
            <option value={5}>every 5 entries</option>
            <option value={10}>every 10 entries</option>
            <option value={0}>off</option>
          </select>
        </label>
      </div>

      <section className="node-grid" aria-label="Cluster nodes">
        {nodeViews.map(n => (
          <div
            key={n.id}
            className={`live-node ${n.crashed ? "crashed" : n.role} ${n.isolated ? "isolated" : ""}`}
          >
            <div className="live-node-top">
              <div className="live-node-id">
                <span>{n.id.toUpperCase()}</span>
                <span className={`pill ${n.crashed ? "crashed" : n.joining ? "joining" : n.role}`}>
                  {n.crashed ? "crashed" : n.joining ? "joining" : n.role}
                </span>
                {n.isolated && <span className="pill isolated">partitioned</span>}
                {n.inJoint && <span className="pill candidate">joint</span>}
              </div>
              <span className="live-node-term">term {n.term}</span>
            </div>

            <div className="live-stats">
              <span>commit #{n.commitIndex}</span>
              <span>snap #{n.snapshotIndex}</span>
              <span>cfg {n.configText}</span>
            </div>

            <div className="live-log">
              {n.snapshotIndex > 0 && (
                <span className="entry-pill snapshot" title="Compacted into durable snapshot">
                  SNAP 1..#{n.snapshotIndex}
                </span>
              )}
              {n.log.length === 0 ? (
                <span className="empty-note">
                  {n.crashed
                    ? "process stopped"
                    : n.snapshotIndex > 0
                      ? "suffix empty (all compacted)"
                      : "empty log"}
                </span>
              ) : (
                n.log.slice(-6).map(entry => (
                  <span
                    key={entry.index}
                    className={`entry-pill ${entry.committed ? "committed" : ""} ${
                      entry.kind === "config" ? "cfg" : entry.kind === "noop" ? "noop" : ""
                    }`}
                    title={
                      entry.kind === "noop"
                        ? "Raft §8 election barrier: commits prior-term entries on leader startup"
                        : entry.committed
                          ? "Committed entry"
                          : "Uncommitted entry"
                    }
                  >
                    #{entry.index} {entry.label}
                  </span>
                ))
              )}
            </div>

            <div className="kv-row">
              <span className="kv-tag">KV:</span>
              {n.kvEntries.length === 0 ? (
                <span className="empty-note">empty</span>
              ) : (
                n.kvEntries.slice(0, 6).map(([k, v]) => (
                  <code key={k} className="kv-chip">
                    {k}={v}
                  </code>
                ))
              )}
              {n.kvEntries.length > 6 && (
                <span className="empty-note">+{n.kvEntries.length - 6} more</span>
              )}
            </div>

            <div className="node-btns">
              <button onClick={() => void toggleCrash(n.id)}>
                {n.crashed ? "Restart WAL" : "Crash"}
              </button>
              <button onClick={() => toggleIsolate(n.id)} disabled={n.crashed}>
                {n.isolated ? "Rejoin" : "Isolate"}
              </button>
              <button
                disabled={n.crashed}
                onClick={() => void submitKV("set", `from_${n.id}`, `t${n.term}`, n.id)}
              >
                Write Here
              </button>
            </div>
          </div>
        ))}
      </section>

      <section className="event-panel">
        <div className="panel-head" style={{ marginBottom: 8 }}>
          <h2>Cluster Event Log</h2>
          <span className="panel-sub">Newest first · durable WAL persisted before every RPC</span>
        </div>
        <div className="event-feed">
          {events.map(ev => (
            <div key={ev.id} className={`event-row ${ev.kind}`}>
              <span className="event-ts">{ev.ts}</span>
              <span>{ev.text}</span>
            </div>
          ))}
        </div>
      </section>
    </div>
  );
}
