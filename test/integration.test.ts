/**
 * Real Multi-Node Integration Tests for `raft-lemmascript`:
 *   1. Real `FileStorage` (fsync + atomic rename) + `InMemoryTransport` AND `HttpTransport`
 *      (real `node:http` TCP sockets) running replicated `KVStateMachine`.
 *   2. Leader crash (`stop()`) + durable disk reload (`FileStorage`) + re-election + catch-up.
 *   3. Network partition + stale leader isolation + minority rejection + partition heal.
 *   4. Automatic log compaction + `InstallSnapshot` (§7) to an empty lagging follower.
 *   5. Live Joint-Consensus dynamic membership change (§6: {s1,s2,s3} -> {s2,s3,s4}) with
 *      leader step-down and full KV replication to the newly joined node.
 *   6. Persist-before-send durability ordering invariant check.
 */

import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { open } from "node:fs/promises";
import http from "node:http";
import { tmpdir } from "node:os";
import path from "node:path";
import { RPC_PROTOCOL_VERSION, commandEntry } from "../src/codec";
import { KVStateMachine, type StateMachine } from "../src/kv";
import type { RaftMessage } from "../src/node";
import { RaftServer } from "../src/server";
import { FileStorage, MemoryStorage, type PersistedState, type RaftStorage } from "../src/storage";
import {
  HttpTransport,
  InMemoryNetwork,
  InMemoryTransport,
  type MessageHandler,
  type RaftTransport,
} from "../src/transport";

async function waitUntil(cond: () => boolean, label: string, timeoutMs = 4000): Promise<void> {
  const deadline = Date.now() + timeoutMs;
  while (Date.now() < deadline) {
    if (cond()) return;
    await new Promise(r => setTimeout(r, 15));
  }
  throw new Error(`Timed out waiting for: ${label}`);
}

function findLeader<R>(servers: RaftServer<R>[]): RaftServer<R> | undefined {
  const leaders = servers.filter(s => s.isRunning && s.node.role === "leader");
  if (leaders.length === 0) return undefined;
  return leaders.sort((a, b) => b.node.currentTerm - a.node.currentTerm)[0];
}

test("3-node FileStorage + InMemoryTransport: election, KV replication, leader crash/reload, partition heal, snapshots (§7), and live joint-consensus membership change (§6)", async () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "raft-ls-int-"));
  const net = new InMemoryNetwork();
  const servers = new Map<string, RaftServer>();
  const kvs = new Map<string, KVStateMachine>();

  function makeServer(id: string, peers: string[], snapshotThreshold = 0, join = false): RaftServer {
    const kv = new KVStateMachine();
    kvs.set(id, kv);
    const storage = new FileStorage(path.join(workDir, `${id}.raft.json`));
    const transport = new InMemoryTransport(id, net);
    const srv = new RaftServer({
      id,
      peers,
      join,
      storage,
      transport,
      stateMachine: kv,
      tickIntervalMs: 12,
      electionTimeoutMin: 4,
      electionTimeoutMax: 9,
      heartbeatInterval: 2,
      snapshotThreshold,
    });
    servers.set(id, srv);
    return srv;
  }

  try {
    // ── Phase 1: Boot 3-node cluster with real FileStorage on disk ──
    const s1 = makeServer("s1", ["s2", "s3"], 6);
    const s2 = makeServer("s2", ["s1", "s3"], 6);
    const s3 = makeServer("s3", ["s1", "s2"], 6);
    await Promise.all([s1.start(), s2.start(), s3.start()]);

    await waitUntil(() => findLeader([s1, s2, s3]) !== undefined, "initial leader election");
    const leader1 = findLeader([s1, s2, s3])!;

    // Commit 10 KV commands (triggering automatic §7 snapshot compaction on disk!)
    for (let i = 1; i <= 10; i++) {
      const res = await leader1.propose(JSON.stringify({ op: "set", key: `k${i}`, value: `v${i}` }));
      assert.equal(res.ok, true, `propose k${i} failed: ${res.error}`);
    }
    const casOk = await leader1.propose(
      JSON.stringify({ op: "cas", key: "k1", expected: "v1", value: "v1-updated" }),
    );
    assert.equal(casOk.ok, true);
    assert.equal(casOk.result, true);

    // Wait for all 3 KV state machines to converge
    await waitUntil(
      () => ["s1", "s2", "s3"].every(id => kvs.get(id)!.get("k10") === "v10" && kvs.get(id)!.get("k1") === "v1-updated"),
      "all 3 nodes converge on 11 commands",
    );

    // Verify durable files exist on disk AND automatic snapshot compaction occurred!
    for (const id of ["s1", "s2", "s3"]) {
      assert.equal(existsSync(path.join(workDir, `${id}.raft.json`)), true);
      assert.ok(servers.get(id)!.node.snapshotIndex >= 6, `${id} should have compacted log`);
    }

    // ── Phase 2: Crash leader, commit more writes on majority, reload crashed leader from FileStorage ──
    const crashedId = leader1.id;
    const survivors = [s1, s2, s3].filter(s => s.id !== crashedId);
    await leader1.stop();

    await waitUntil(() => findLeader(survivors) !== undefined, "new leader after crash");
    const leader2 = findLeader(survivors)!;
    assert.notEqual(leader2.id, crashedId);

    for (let i = 11; i <= 18; i++) {
      const res = await leader2.propose(JSON.stringify({ op: "set", key: `k${i}`, value: `v${i}` }));
      assert.equal(res.ok, true);
    }

    // Reload crashed node strictly from its FileStorage file on disk (fresh KVStateMachine!)
    const restarted = makeServer(
      crashedId,
      ["s1", "s2", "s3"].filter(x => x !== crashedId),
      6,
    );
    await restarted.start();
    await waitUntil(
      () => kvs.get(crashedId)!.get("k18") === "v18" && kvs.get(crashedId)!.get("k1") === "v1-updated",
      "restarted node catches up via InstallSnapshot + AppendEntries after FileStorage reload",
    );

    // ── Phase 3: Network partition — isolate current leader, verify minority cannot commit, heal ──
    const allThree = ["s1", "s2", "s3"].map(id => servers.get(id)!);
    const isolatedLeader = findLeader(allThree)!;
    const oldTerm = isolatedLeader.node.currentTerm;
    const majority = allThree.filter(s => s.id !== isolatedLeader.id);
    net.isolate(isolatedLeader.id);

    // Proposal to isolated minority leader must NOT commit
    const staleProp = await isolatedLeader.propose(
      JSON.stringify({ op: "set", key: "stale", value: "must-not-commit" }),
      250,
    );
    assert.equal(staleProp.ok, false);

    // Majority elects new leader & commits (note: isolatedLeader may step down via CheckQuorum and bump its own isolated term)
    await waitUntil(
      () => {
        const l = findLeader(majority);
        return l !== undefined && l.node.currentTerm > oldTerm;
      },
      "majority elects new leader during partition",
    );
    const majLeader = findLeader(majority)!;
    const majRes = await majLeader.propose(JSON.stringify({ op: "set", key: "after_partition", value: "yes" }));
    assert.equal(majRes.ok, true);

    // Heal partition -> stale leader steps down, overwrites uncommitted entry, converges!
    net.heal();
    await waitUntil(
      () =>
        kvs.get(isolatedLeader.id)!.get("after_partition") === "yes" &&
        kvs.get(isolatedLeader.id)!.get("stale") === undefined &&
        isolatedLeader.node.role === "follower",
      "stale leader heals, overwrites uncommitted entry, and converges",
    );

    // ── Phase 4: Live Joint-Consensus Membership Change (§6): {s1,s2,s3} -> {s2,s3,s4} ──
    const s4 = makeServer("s4", ["s1", "s2", "s3"], 6, true);
    await s4.start();

    const curLeader = findLeader(allThree)!;
    const cfgRes = await curLeader.proposeConfigChange(["s2", "s3", "s4"]);
    assert.equal(cfgRes.ok, true, `proposeConfigChange failed: ${cfgRes.reason}`);

    // Wait for C_old,new -> C_new to commit and s4 to receive full snapshot + log!
    await waitUntil(
      () =>
        kvs.get("s4")!.get("after_partition") === "yes" &&
        kvs.get("s4")!.get("k18") === "v18" &&
        !servers.get("s4")!.node.config.inJoint &&
        servers.get("s4")!.node.config.oldMembers.join(",") === "s2,s3,s4",
      "s4 joins via joint consensus + InstallSnapshot and commits C_new",
    );

    // Stop removed node s1 completely -> new cluster {s2, s3, s4} keeps serving writes!
    await servers.get("s1")!.stop();
    const newCluster = ["s2", "s3", "s4"].map(id => servers.get(id)!);
    await waitUntil(() => findLeader(newCluster) !== undefined, "leader in C_new = {s2,s3,s4}");
    const newLeader = findLeader(newCluster)!;
    const postReconf = await newLeader.propose(JSON.stringify({ op: "set", key: "reconfigured", value: "ok" }));
    assert.equal(postReconf.ok, true);
    await waitUntil(
      () => newCluster.every(s => kvs.get(s.id)!.get("reconfigured") === "ok"),
      "all members of C_new apply post-reconfiguration write",
    );
  } finally {
    await Promise.all([...servers.values()].map(s => s.stop()));
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("persist-before-send invariant: storage.save ALWAYS completes before any outbound RPC is sent", async () => {
  const events: string[] = [];
  const innerStore = new MemoryStorage();
  const net = new InMemoryNetwork();
  const innerTransport = new InMemoryTransport("s1", net);

  const trackedStorage: RaftStorage = {
    load: () => innerStore.load(),
    async save(state: PersistedState) {
      events.push("save:start");
      await new Promise(r => setTimeout(r, 5));
      await innerStore.save(state);
      events.push("save:done");
    },
  };
  const trackedTransport: RaftTransport = {
    id: "s1",
    start: (h: MessageHandler) => innerTransport.start(h),
    stop: () => innerTransport.stop(),
    async send(msg: RaftMessage) {
      events.push(`send:${msg.type}`);
      await innerTransport.send(msg);
    },
  };

  const s1 = new RaftServer({
    id: "s1",
    peers: ["s2", "s3"],
    storage: trackedStorage,
    transport: trackedTransport,
    stateMachine: new KVStateMachine(),
    tickIntervalMs: 10,
    electionTimeoutMin: 2,
    electionTimeoutMax: 2,
    heartbeatInterval: 1,
    preVote: false,
  });

  try {
    await s1.start();
    await waitUntil(() => events.some(e => e.startsWith("send:RequestVoteReq")), "s1 sends RequestVoteReq");
    const firstSaveDone = events.indexOf("save:done");
    const firstSend = events.findIndex(e => e.startsWith("send:"));
    assert.ok(firstSaveDone >= 0, "expected storage.save to complete");
    assert.ok(firstSend > firstSaveDone, `expected save:done before send, got ${JSON.stringify(events)}`);
  } finally {
    await s1.stop();
  }
});

test("slow/hung peer transport.send does not stall RaftServer queue for healthy majority", async () => {
  const net = new InMemoryNetwork();
  const makeHungPeerTransport = (id: string): RaftTransport => {
    const inner = new InMemoryTransport(id, net);
    return {
      id,
      start: h => inner.start(h),
      stop: () => inner.stop(),
      async send(msg) {
        if (msg.to === "s3") {
          // Simulate a blackholed peer taking 500ms to time out
          await new Promise(r => setTimeout(r, 500));
          return;
        }
        await inner.send(msg);
      },
    };
  };

  const kv1 = new KVStateMachine();
  const kv2 = new KVStateMachine();
  const s1 = new RaftServer({
    id: "s1",
    peers: ["s2", "s3"],
    storage: new MemoryStorage(),
    transport: makeHungPeerTransport("s1"),
    stateMachine: kv1,
    tickIntervalMs: 12,
    electionTimeoutMin: 3,
    electionTimeoutMax: 6,
    heartbeatInterval: 2,
  });
  const s2 = new RaftServer({
    id: "s2",
    peers: ["s1", "s3"],
    storage: new MemoryStorage(),
    transport: makeHungPeerTransport("s2"),
    stateMachine: kv2,
    tickIntervalMs: 12,
    electionTimeoutMin: 3,
    electionTimeoutMax: 6,
    heartbeatInterval: 2,
  });

  try {
    await Promise.all([s1.start(), s2.start()]);
    await waitUntil(() => findLeader([s1, s2]) !== undefined, "majority {s1,s2} elects leader despite hung s3");
    const leader = findLeader([s1, s2])!;
    const t0 = Date.now();
    const r = await leader.propose(JSON.stringify({ op: "set", key: "fast", value: "yes" }), 1000);
    const elapsed = Date.now() - t0;
    assert.equal(r.ok, true, `propose failed: ${r.error}`);
    assert.ok(elapsed < 400, `expected commit well below 500ms hung-peer delay, took ${elapsed}ms`);
  } finally {
    await Promise.all([s1.stop(), s2.stop()]);
  }
});

test("persistence failure injection: failed storage.save fails closed so retransmitted AppendEntries cannot acknowledge undurable entries", async () => {
  const net = new InMemoryNetwork();
  const s1Store = new MemoryStorage();
  const s2Inner = new MemoryStorage();
  let failS2Saves = false;
  let s2SaveAttempts = 0;

  const flakyS2Store: RaftStorage = {
    load: () => s2Inner.load(),
    async save(state: PersistedState) {
      s2SaveAttempts += 1;
      if (failS2Saves) {
        throw new Error("injected disk write failure");
      }
      await s2Inner.save(state);
    },
  };

  const kv1 = new KVStateMachine();
  const kv2 = new KVStateMachine();
  const s1 = new RaftServer({
    id: "s1",
    peers: ["s2", "s3"],
    storage: s1Store,
    transport: new InMemoryTransport("s1", net),
    stateMachine: kv1,
    tickIntervalMs: 12,
    electionTimeoutMin: 2,
    electionTimeoutMax: 2,
    heartbeatInterval: 2,
    rng: () => 0,
  });
  let s2Error: Error | null = null;
  const s2 = new RaftServer({
    id: "s2",
    peers: ["s1", "s3"],
    storage: flakyS2Store,
    transport: new InMemoryTransport("s2", net),
    stateMachine: kv2,
    tickIntervalMs: 12,
    electionTimeoutMin: 15,
    electionTimeoutMax: 15,
    heartbeatInterval: 2,
    rng: () => 0,
    onError: err => {
      s2Error = err;
    },
  });

  try {
    await Promise.all([s1.start(), s2.start()]);
    await waitUntil(() => s1.isRunning && s1.node.role === "leader", "s1 elected initial leader");
    // Ensure initial election no-op committed on both nodes before injecting fault
    const warm = await s1.propose(JSON.stringify({ op: "set", key: "warm", value: "ok" }));
    assert.equal(warm.ok, true);
    await waitUntil(() => kv1.get("warm") === "ok" && kv2.get("warm") === "ok", "warmup entry replicated");

    // Inject disk write failure on follower s2, then propose on leader s1!
    failS2Saves = true;
    const attemptsBefore = s2SaveAttempts;
    const prop = await s1.propose(JSON.stringify({ op: "set", key: "durable_only", value: "v1" }), 350);
    assert.equal(prop.ok, false, "leader must NOT commit when follower persistence fails");
    assert.equal(s2.isRunning, false, "follower must fail closed after storage.save rejection");
    assert.ok(s2Error !== null, "onError should observe persistence failure");
    assert.equal(s2SaveAttempts, attemptsBefore + 1, "retransmissions after fail-closed must not keep mutating/saving");

    // Durable storage on s2 must NOT contain the failed entry
    const persistedS2 = await s2Inner.load();
    assert.ok(persistedS2 !== null);
    assert.equal(
      persistedS2.log.some(e => e.payload.tag === "command" && e.payload.command.includes("durable_only")),
      false,
      "failed save must not exist in durable storage",
    );

    // Heal disk fault and restart s2 cleanly from durable storage -> leader retransmits, s2 persists & commits!
    failS2Saves = false;
    await s2.start();
    await waitUntil(
      () => kv1.get("durable_only") === "v1" && kv2.get("durable_only") === "v1",
      "restarted s2 durably persists and applies retransmitted entry",
    );
  } finally {
    await Promise.all([s1.stop(), s2.stop()]);
  }
});

test("leader persistence failure on propose() fails closed and never transmits unsaved entries", async () => {
  const net = new InMemoryNetwork();
  const s1Inner = new MemoryStorage();
  let failS1Saves = false;
  const flakyS1Store: RaftStorage = {
    load: () => s1Inner.load(),
    async save(state: PersistedState) {
      if (failS1Saves) throw new Error("leader disk full");
      await s1Inner.save(state);
    },
  };

  const sentFromS1: RaftMessage[] = [];
  net.onMessage = (msg, _dropped) => {
    if (msg.from === "s1") sentFromS1.push(msg);
  };

  const kv1 = new KVStateMachine();
  const kv2 = new KVStateMachine();
  const s1 = new RaftServer({
    id: "s1",
    peers: ["s2", "s3"],
    storage: flakyS1Store,
    transport: new InMemoryTransport("s1", net),
    stateMachine: kv1,
    tickIntervalMs: 12,
    electionTimeoutMin: 2,
    electionTimeoutMax: 3,
    heartbeatInterval: 2,
  });
  const s2 = new RaftServer({
    id: "s2",
    peers: ["s1", "s3"],
    storage: new MemoryStorage(),
    transport: new InMemoryTransport("s2", net),
    stateMachine: kv2,
    tickIntervalMs: 12,
    electionTimeoutMin: 15,
    electionTimeoutMax: 20,
    heartbeatInterval: 2,
  });

  try {
    await Promise.all([s1.start(), s2.start()]);
    await waitUntil(() => s1.isRunning && s1.node.role === "leader", "s1 elected leader");
    const warm = await s1.propose(JSON.stringify({ op: "set", key: "init", value: "1" }));
    assert.equal(warm.ok, true);

    sentFromS1.length = 0;
    failS1Saves = true;
    const res = await s1.propose(JSON.stringify({ op: "set", key: "never_sent", value: "bad" }), 300);
    assert.equal(res.ok, false);
    assert.equal(s1.isRunning, false);
    assert.ok(s1.lastError?.message.includes("leader disk full"));
    await new Promise(r => setTimeout(r, 80));
    assert.equal(
      sentFromS1.some(
        m =>
          m.type === "AppendEntriesReq" &&
          m.entries.some(e => e.payload.tag === "command" && e.payload.command.includes("never_sent")),
      ),
      false,
      "unsaved entry must never be transmitted to followers",
    );
    assert.equal(kv2.get("never_sent"), undefined);
  } finally {
    await Promise.all([s1.stop(), s2.stop()]);
  }
});

test("full-cluster restart recovery: committed entries become visible on all nodes without any new client writes (Raft §8 no-op)", async () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "raft-ls-restart-"));
  const net = new InMemoryNetwork();
  const ids = ["s1", "s2", "s3"];

  function bootAll() {
    const kvs = new Map<string, KVStateMachine>();
    const srvs = ids.map(id => {
      const kv = new KVStateMachine();
      kvs.set(id, kv);
      return new RaftServer({
        id,
        peers: ids.filter(p => p !== id),
        storage: new FileStorage(path.join(workDir, `${id}.raft.json`)),
        transport: new InMemoryTransport(id, net),
        stateMachine: kv,
        tickIntervalMs: 12,
        electionTimeoutMin: 4,
        electionTimeoutMax: 8,
        heartbeatInterval: 2,
        snapshotThreshold: 0, // keep entries strictly in WAL log (snapshotIndex === 0)
      });
    });
    return { srvs, kvs };
  }

  let run1 = bootAll();
  let run2: ReturnType<typeof bootAll> | null = null;
  try {
    await Promise.all(run1.srvs.map(s => s.start()));
    await waitUntil(() => findLeader(run1.srvs) !== undefined, "initial leader");
    const l1 = findLeader(run1.srvs)!;
    assert.equal((await l1.propose(JSON.stringify({ op: "set", key: "alpha", value: "1" }))).ok, true);
    assert.equal((await l1.propose(JSON.stringify({ op: "set", key: "beta", value: "2" }))).ok, true);
    await waitUntil(
      () => ids.every(id => run1.kvs.get(id)!.get("beta") === "2"),
      "initial writes replicated before full-cluster stop",
    );

    // Stop ALL 3 servers simultaneously (full-cluster restart!)
    await Promise.all(run1.srvs.map(s => s.stop()));

    // Boot ALL 3 servers fresh with empty KVStateMachines and send ZERO new client writes!
    run2 = bootAll();
    await Promise.all(run2.srvs.map(s => s.start()));

    await waitUntil(
      () =>
        ids.every(
          id =>
            run2!.kvs.get(id)!.get("alpha") === "1" &&
            run2!.kvs.get(id)!.get("beta") === "2",
        ),
      "all 3 nodes recover & apply previously committed writes via leader election no-op with zero new client writes",
    );
  } finally {
    await Promise.all(run1.srvs.map(s => s.stop()));
    if (run2) await Promise.all(run2.srvs.map(s => s.stop()));
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("3-to-5 membership expansion with joining nodes (`join: true`) prevents split brain under partition", async () => {
  const net = new InMemoryNetwork();
  const servers = new Map<string, RaftServer>();
  const kvs = new Map<string, KVStateMachine>();

  function addNode(id: string, peers: string[], join: boolean): RaftServer {
    const kv = new KVStateMachine();
    kvs.set(id, kv);
    const srv = new RaftServer({
      id,
      peers,
      join,
      storage: new MemoryStorage(),
      transport: new InMemoryTransport(id, net),
      stateMachine: kv,
      tickIntervalMs: 12,
      electionTimeoutMin: 3,
      electionTimeoutMax: 7,
      heartbeatInterval: 2,
    });
    servers.set(id, srv);
    return srv;
  }

  try {
    const s1 = addNode("s1", ["s2", "s3"], false);
    const s2 = addNode("s2", ["s1", "s3"], false);
    const s3 = addNode("s3", ["s1", "s2"], false);
    // Spawn joining s4 & s5 BEFORE reconfiguration with `join: true`!
    const s4 = addNode("s4", ["s1", "s2", "s3", "s5"], true);
    const s5 = addNode("s5", ["s1", "s2", "s3", "s4"], true);

    // Partition {s1, s2} from {s3, s4, s5} right from startup!
    for (const a of ["s1", "s2"]) {
      for (const b of ["s3", "s4", "s5"]) {
        net.block(a, b);
        net.block(b, a);
      }
    }

    await Promise.all([s1, s2, s3, s4, s5].map(s => s.start()));
    await waitUntil(() => findLeader([s1, s2]) !== undefined, "{s1,s2} elects leader in C_old");

    // Let election timers run across {s3, s4, s5}: they MUST NOT elect a second leader!
    for (let i = 0; i < 20; i++) {
      assert.equal(findLeader([s3, s4, s5]), undefined, "disjoint {s3,s4,s5} must not elect a leader before C_old,new");
      await new Promise(r => setTimeout(r, 15));
    }

    // Commit on {s1, s2}, then heal and cleanly expand to {s1, s2, s3, s4, s5}
    const l1 = findLeader([s1, s2])!;
    assert.equal((await l1.propose(JSON.stringify({ op: "set", key: "before_expand", value: "safe" }))).ok, true);

    net.heal();
    const cfg = await l1.proposeConfigChange(["s1", "s2", "s3", "s4", "s5"]);
    assert.equal(cfg.ok, true, `3->5 reconfigure failed: ${cfg.reason}`);

    await waitUntil(
      () =>
        ["s1", "s2", "s3", "s4", "s5"].every(
          id =>
            kvs.get(id)!.get("before_expand") === "safe" &&
            !servers.get(id)!.node.config.inJoint &&
            servers.get(id)!.node.config.oldMembers.length === 5,
        ),
      "all 5 nodes converge on C_new = {s1..s5}",
    );

    // Stop s1 and s2 -> {s3, s4, s5} is now a legitimate 3/5 majority of C_new and serves writes!
    await Promise.all([s1.stop(), s2.stop()]);
    await waitUntil(() => findLeader([s3, s4, s5]) !== undefined, "{s3,s4,s5} elects leader in C_new");
    const l2 = findLeader([s3, s4, s5])!;
    assert.equal((await l2.propose(JSON.stringify({ op: "set", key: "after_expand", value: "ok" }))).ok, true);
    await waitUntil(
      () => [s3, s4, s5].every(s => kvs.get(s.id)!.get("after_expand") === "ok"),
      "{s3,s4,s5} commits and applies post-expansion write",
    );
  } finally {
    await Promise.all([...servers.values()].map(s => s.stop()));
  }
});

test("restarting an original node with empty storage preserves bootstrap membership and prevents 3->5 split brain", async () => {
  const net = new InMemoryNetwork();
  const bootstrapMembers = ["s1", "s2", "s3"];
  const stores = new Map<string, MemoryStorage>([
    ["s1", new MemoryStorage()],
    ["s2", new MemoryStorage()],
    ["s3", new MemoryStorage()],
    ["s4", new MemoryStorage()],
    ["s5", new MemoryStorage()],
  ]);
  const kvs = new Map<string, KVStateMachine>();
  const servers = new Map<string, RaftServer>();

  function makeNode(id: string, initialMembers: string[]): RaftServer {
    const kv = new KVStateMachine();
    kvs.set(id, kv);
    const srv = new RaftServer({
      id,
      initialMembers,
      storage: stores.get(id)!,
      transport: new InMemoryTransport(id, net),
      stateMachine: kv,
      tickIntervalMs: 12,
      electionTimeoutMin: 3,
      electionTimeoutMax: 6,
      heartbeatInterval: 2,
    });
    servers.set(id, srv);
    return srv;
  }

  try {
    const s1 = makeNode("s1", bootstrapMembers);
    const s2 = makeNode("s2", bootstrapMembers);
    const s3Initial = makeNode("s3", bootstrapMembers);

    // Crash s3 BEFORE its first save (storage remains empty!)
    await s3Initial.start();
    await s3Initial.stop();
    assert.equal(await stores.get("s3")!.load(), null);

    // Boot s1 + s2 and commit x = "v1"
    await Promise.all([s1.start(), s2.start()]);
    await waitUntil(() => findLeader([s1, s2]) !== undefined, "s1+s2 elect leader");
    const l1 = findLeader([s1, s2])!;
    assert.equal((await l1.propose(JSON.stringify({ op: "set", key: "x", value: "v1" }))).ok, true);

    // Isolate {s1, s2} from {s3, s4, s5}, spawn joining s4 & s5, and restart s3 with empty storage + preserved bootstrapMembers
    for (const a of ["s1", "s2"]) {
      for (const b of ["s3", "s4", "s5"]) {
        net.block(a, b);
        net.block(b, a);
      }
    }
    const s4 = makeNode("s4", []);
    const s5 = makeNode("s5", []);
    const s3Restarted = makeNode("s3", bootstrapMembers);
    await Promise.all([s4.start(), s5.start(), s3Restarted.start()]);

    // {s3, s4, s5} MUST NOT elect a leader or commit y at the same term/index!
    for (let i = 0; i < 20; i++) {
      assert.equal(findLeader([s3Restarted, s4, s5]), undefined, "restarted s3 + joiners must not split-brain");
      await new Promise(r => setTimeout(r, 15));
    }

    // Heal partition -> s3 catches up to x = "v1" cleanly
    net.heal();
    await waitUntil(() => kvs.get("s3")!.get("x") === "v1", "s3 catches up to x=v1 after heal");
  } finally {
    await Promise.all([...servers.values()].map(s => s.stop()));
  }
});

test("removed follower kept alive (both reachable and partitioned-then-healed) does not disrupt new cluster terms", async () => {
  const net = new InMemoryNetwork();
  const servers = new Map<string, RaftServer>();
  const kvs = new Map<string, KVStateMachine>();

  function addNode(id: string, initialMembers: string[]): RaftServer {
    const kv = new KVStateMachine();
    kvs.set(id, kv);
    const srv = new RaftServer({
      id,
      initialMembers,
      storage: new MemoryStorage(),
      transport: new InMemoryTransport(id, net),
      stateMachine: kv,
      tickIntervalMs: 12,
      electionTimeoutMin: 4,
      electionTimeoutMax: 7,
      heartbeatInterval: 2,
    });
    servers.set(id, srv);
    return srv;
  }

  try {
    const init = ["s1", "s2", "s3"];
    const s1 = addNode("s1", init);
    const s2 = addNode("s2", init);
    const s3 = addNode("s3", init);
    const s4 = addNode("s4", []);
    await Promise.all([s1, s2, s3, s4].map(s => s.start()));

    await waitUntil(() => findLeader([s1, s2, s3]) !== undefined, "initial leader");
    const l1 = findLeader([s1, s2, s3])!;
    assert.equal((await l1.propose(JSON.stringify({ op: "set", key: "k0", value: "ok" }))).ok, true);

    // Reconfigure {s1, s2, s3} -> {s2, s3, s4} while keeping removed s1 running!
    assert.equal((await l1.proposeConfigChange(["s2", "s3", "s4"])).ok, true);
    await waitUntil(
      () =>
        ["s2", "s3", "s4"].every(
          id => !servers.get(id)!.node.config.inJoint && servers.get(id)!.node.config.oldMembers.join(",") === "s2,s3,s4",
        ),
      "C_new committed on {s2, s3, s4}",
    );
    await waitUntil(() => findLeader([s2, s3, s4]) !== undefined, "leader in C_new = {s2, s3, s4}");

    // Even if s1 is kept alive AND even if a rogue removed node sends high-term RequestVoteReq
    // (as if s1 had been partitioned during C_new), the healthy {s2, s3, s4} cluster stays on a stable term!
    const stableLeader = findLeader([s2, s3, s4])!;
    const stableTerm = stableLeader.node.currentTerm;
    // Inject disruptive high-term RequestVoteReq from removed s1 directly into all 3 C_new nodes
    for (const target of ["s2", "s3", "s4"]) {
      net.deliver({
        type: "RequestVoteReq",
        protocolVersion: RPC_PROTOCOL_VERSION,
        term: stableTerm + 10,
        from: "s1",
        to: target,
        lastLogIdx: 99,
        lastLogTerm: stableTerm + 10,
      });
    }
    await new Promise(r => setTimeout(r, 350));

    // Term must NOT have jumped and leader must NOT have been disrupted!
    for (const s of [s2, s3, s4]) {
      assert.equal(s.node.currentTerm, stableTerm, `removed s1 must not bump ${s.id}'s term`);
    }
    const postWrite = await stableLeader.propose(JSON.stringify({ op: "set", key: "steady", value: "yes" }));
    assert.equal(postWrite.ok, true);
    await waitUntil(
      () => [s2, s3, s4].every(s => kvs.get(s.id)!.get("steady") === "yes"),
      "all C_new members apply write without disruption",
    );
  } finally {
    await Promise.all([...servers.values()].map(s => s.stop()));
  }
});

test("FileStorage directory fsync EIO triggers fail-closed persistence while unsupported EINVAL is tolerated", async () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "raft-ls-dirsync-"));
  const net = new InMemoryNetwork();
  let dirSyncErrCode: string | null = null;

  const injectedOpen: typeof open = (async (filePath: Parameters<typeof open>[0], flags?: Parameters<typeof open>[1], mode?: Parameters<typeof open>[2]) => {
    const fh = await open(filePath, flags, mode);
    if (String(filePath) === path.resolve(workDir) && dirSyncErrCode) {
      const code = dirSyncErrCode;
      return new Proxy(fh, {
        get(target, prop, receiver) {
          if (prop === "sync") {
            return async () => {
              throw Object.assign(new Error(`injected dir sync ${code}`), { code });
            };
          }
          const val = Reflect.get(target, prop, receiver);
          return typeof val === "function" ? val.bind(target) : val;
        },
      });
    }
    return fh;
  }) as typeof open;

  const s1 = new RaftServer({
    id: "s1",
    initialMembers: ["s1"],
    storage: new FileStorage(path.join(workDir, "s1.raft.json"), { open: injectedOpen }),
    transport: new InMemoryTransport("s1", net),
    stateMachine: new KVStateMachine(),
    tickIntervalMs: 12,
    electionTimeoutMin: 2,
    electionTimeoutMax: 2,
    heartbeatInterval: 2,
  });

  try {
    // Unsupported EINVAL on directory fsync is tolerated
    dirSyncErrCode = "EINVAL";
    await s1.start();
    await waitUntil(() => s1.isRunning && s1.node.role === "leader", "single-node leader with EINVAL dir sync");
    const okProp = await s1.propose(JSON.stringify({ op: "set", key: "k1", value: "v1" }));
    assert.equal(okProp.ok, true);

    // Genuine EIO on directory fsync MUST fail closed!
    dirSyncErrCode = "EIO";
    const failProp = await s1.propose(JSON.stringify({ op: "set", key: "k2", value: "v2" }), 300);
    assert.equal(failProp.ok, false, "EIO during directory fsync must reject client propose");
    assert.equal(s1.isRunning, false, "server must fail closed on directory fsync EIO");
    assert.ok(s1.lastError?.message.includes("EIO"), `expected EIO in lastError, got ${s1.lastError?.message}`);
  } finally {
    await s1.stop();
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("custom strict-JSON StateMachine starts cleanly on empty storage and receives reserved-looking application strings verbatim", async () => {
  const net = new InMemoryNetwork();
  const applied: string[] = [];
  let restoreCalls = 0;

  // Strict JSON-based custom StateMachine that throws SyntaxError if passed restore("")!
  const strictMachine: StateMachine<string> = {
    apply(command: string) {
      applied.push(command);
      return command;
    },
    snapshot() {
      return JSON.stringify({ applied });
    },
    restore(data: string) {
      restoreCalls += 1;
      const parsed = JSON.parse(data) as { applied: string[] };
      applied.splice(0, applied.length, ...parsed.applied);
    },
  };

  const s1 = new RaftServer<string>({
    id: "s1",
    initialMembers: ["s1"],
    storage: new MemoryStorage(),
    transport: new InMemoryTransport("s1", net),
    stateMachine: strictMachine,
    tickIntervalMs: 12,
    electionTimeoutMin: 2,
    electionTimeoutMax: 2,
    heartbeatInterval: 2,
  });

  try {
    await s1.start();
    assert.equal(restoreCalls, 0, "fresh startup on empty storage must not call restore('')");
    await waitUntil(() => s1.isRunning && s1.node.role === "leader", "custom state machine leader elected");

    const r1 = await s1.propose("__raft_noop__");
    assert.equal(r1.ok, true);
    assert.equal(r1.result, "__raft_noop__");

    const cfgLike = '__raft_cfg__:{"oldMembers":["evil"],"newMembers":["evil"],"inJoint":false}';
    const r2 = await s1.propose(cfgLike);
    assert.equal(r2.ok, true);
    assert.equal(r2.result, cfgLike);

    assert.deepEqual(applied, ["__raft_noop__", cfgLike]);
    assert.deepEqual(s1.node.config.oldMembers, ["s1"]);
  } finally {
    await s1.stop();
  }
});

test("legacy unversioned WAL on disk is rejected by FileStorage.load() and RaftServer.start()", async () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "raft-ls-legacy-wal-"));
  const walPath = path.join(workDir, "s1.json");
  const legacyPayload = {
    currentTerm: 2,
    votedFor: "s1",
    snapshotIndex: 0,
    snapshotTerm: 0,
    snapshotData: "",
    snapshotConfig: { oldMembers: ["s1", "s2", "s3"], newMembers: ["s1", "s2", "s3"], inJoint: false },
    log: [
      { term: 1, command: "__raft_noop__" },
      { term: 1, command: '__raft_cfg__:{"oldMembers":["s1","s2","s3"],"newMembers":["s2","s3","s4"],"inJoint":true}' },
      { term: 2, command: JSON.stringify({ op: "set", key: "k", value: "v" }) },
    ],
  };
  writeFileSync(walPath, JSON.stringify(legacyPayload) + "\n", "utf8");

  const storage = new FileStorage(walPath);
  const net = new InMemoryNetwork();
  const s1 = new RaftServer({
    id: "s1",
    initialMembers: ["s1", "s2", "s3"],
    storage,
    transport: new InMemoryTransport("s1", net),
    stateMachine: new KVStateMachine(),
  });

  try {
    await assert.rejects(() => storage.load(), /Unsupported Raft WAL formatVersion/);
    await assert.rejects(() => s1.start(), /Unsupported Raft WAL formatVersion/);
    assert.equal(s1.isRunning, false);
  } finally {
    await s1.stop();
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("in-place RaftServer stop/start without snapshots does not duplicate custom state-machine effects (no reset() method)", async () => {
  const net = new InMemoryNetwork();
  const storage = new MemoryStorage();
  let count = 0;

  // Custom non-idempotent counter state machine with strict JSON restore and NO optional reset() method.
  const counterMachine: StateMachine<number> = {
    apply(command: string) {
      if (command === "inc") count += 1;
      return count;
    },
    snapshot() {
      return JSON.stringify({ count });
    },
    restore(data: string) {
      const parsed = JSON.parse(data) as { count: number };
      count = parsed.count;
    },
  };

  const s1 = new RaftServer<number>({
    id: "s1",
    initialMembers: ["s1"],
    storage,
    transport: new InMemoryTransport("s1", net),
    stateMachine: counterMachine,
    tickIntervalMs: 12,
    electionTimeoutMin: 2,
    electionTimeoutMax: 2,
    heartbeatInterval: 2,
    snapshotThreshold: 0,
  });

  try {
    await s1.start();
    await waitUntil(() => s1.isRunning && s1.node.role === "leader", "counter leader elected");
    const r1 = await s1.propose("inc");
    assert.equal(r1.ok, true);
    assert.equal(count, 1);

    // In-place restart cycle 1 (no snapshot): replay must reset via initial snapshot and keep count === 1
    await s1.stop();
    await s1.start();
    await waitUntil(() => s1.isRunning && s1.node.role === "leader" && s1.node.lastApplied >= r1.index!, "restarted leader replays log");
    assert.equal(count, 1, "in-place restart must not duplicate prior committed increments");

    // In-place restart cycle 2 + second write: count must advance cleanly from 1 -> 2
    await s1.stop();
    await s1.start();
    await waitUntil(() => s1.isRunning && s1.node.role === "leader" && s1.node.lastApplied >= r1.index!, "second restart replays log");
    assert.equal(count, 1);

    const r2 = await s1.propose("inc");
    assert.equal(r2.ok, true);
    assert.equal(count, 2);
  } finally {
    await s1.stop();
  }
});

test("asymmetric partition (A->B one-way, B<->C symmetric) recovers via leader CheckQuorum and elects new leader in {B,C}", async () => {
  const net = new InMemoryNetwork();
  const kvs = new Map<string, KVStateMachine>();
  const servers: RaftServer[] = [];

  for (const id of ["s1", "s2", "s3"]) {
    const kv = new KVStateMachine();
    kvs.set(id, kv);
    servers.push(
      new RaftServer({
        id,
        initialMembers: ["s1", "s2", "s3"],
        storage: new MemoryStorage(),
        transport: new InMemoryTransport(id, net),
        stateMachine: kv,
        tickIntervalMs: 12,
        electionTimeoutMin: 4,
        electionTimeoutMax: 7,
        heartbeatInterval: 2,
      }),
    );
  }

  try {
    await Promise.all(servers.map(s => s.start()));
    await waitUntil(() => findLeader(servers) !== undefined, "initial 3-node leader");
    const oldLeader = findLeader(servers)!;
    const others = servers.filter(s => s.id !== oldLeader.id);
    const [b, c] = others;

    // Asymmetric partition: oldLeader -> b still flows (heartbeats keep arriving at b!),
    // while b -> oldLeader and oldLeader <-> c are blocked. b <-> c remains healthy.
    net.block(b.id, oldLeader.id);
    net.block(oldLeader.id, c.id);
    net.block(c.id, oldLeader.id);

    await waitUntil(
      () => oldLeader.node.role !== "leader" && findLeader([b, c]) !== undefined,
      "oldLeader steps down via CheckQuorum and {b,c} elects a new leader",
    );
    const newLeader = findLeader([b, c])!;
    const res = await newLeader.propose(JSON.stringify({ op: "set", key: "recovered", value: "yes" }));
    assert.equal(res.ok, true);
    await waitUntil(
      () => kvs.get(b.id)!.get("recovered") === "yes" && kvs.get(c.id)!.get("recovered") === "yes",
      "{b,c} commits and applies write after asymmetric partition recovery",
    );
  } finally {
    await Promise.all(servers.map(s => s.stop()));
  }
});

test("KVStateMachine __proto__ key survives automatic snapshot compaction and restart from FileStorage", async () => {
  const workDir = mkdtempSync(path.join(tmpdir(), "raft-ls-proto-snap-"));
  const walPath = path.join(workDir, "s1.raft.json");
  const net = new InMemoryNetwork();

  const kv1 = new KVStateMachine();
  const s1 = new RaftServer({
    id: "s1",
    initialMembers: ["s1"],
    storage: new FileStorage(walPath),
    transport: new InMemoryTransport("s1", net),
    stateMachine: kv1,
    tickIntervalMs: 12,
    electionTimeoutMin: 2,
    electionTimeoutMax: 2,
    heartbeatInterval: 2,
    snapshotThreshold: 3,
  });

  let s1Restarted: RaftServer | null = null;
  try {
    await s1.start();
    await waitUntil(() => s1.isRunning && s1.node.role === "leader", "s1 elected");
    assert.equal((await s1.propose(JSON.stringify({ op: "set", key: "__proto__", value: "proto-survived" }))).ok, true);
    assert.equal((await s1.propose(JSON.stringify({ op: "set", key: "a", value: "1" }))).ok, true);
    assert.equal((await s1.propose(JSON.stringify({ op: "set", key: "b", value: "2" }))).ok, true);
    assert.ok(s1.node.snapshotIndex >= 3, "expected automatic snapshot compaction at index >= 3");
    assert.equal(kv1.get("__proto__"), "proto-survived");
    await s1.stop();

    const kvReloaded = new KVStateMachine();
    s1Restarted = new RaftServer({
      id: "s1",
      initialMembers: ["s1"],
      storage: new FileStorage(walPath),
      transport: new InMemoryTransport("s1", net),
      stateMachine: kvReloaded,
      tickIntervalMs: 12,
      electionTimeoutMin: 2,
      electionTimeoutMax: 2,
      heartbeatInterval: 2,
      snapshotThreshold: 3,
    });
    await s1Restarted.start();
    // Immediately after start(), __proto__ and a come straight from the restored snapshot before log replay!
    assert.equal(kvReloaded.get("__proto__"), "proto-survived", "__proto__ key must survive snapshot compaction & restart");
    assert.equal(kvReloaded.get("a"), "1");
    await waitUntil(() => s1Restarted!.node.role === "leader" && kvReloaded.get("b") === "2", "log suffix after snapshot replays on restart");
    assert.equal(kvReloaded.get("__proto__"), "proto-survived");
    assert.equal(kvReloaded.get("b"), "2");
  } finally {
    await s1.stop();
    if (s1Restarted) await s1Restarted.stop();
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("real HttpTransport (node:http TCP sockets) + FileStorage 3-node replicated KV cluster", async t => {
  const workDir = mkdtempSync(path.join(tmpdir(), "raft-ls-http-"));
  const t1 = new HttpTransport({ id: "s1", peers: {} });
  const t2 = new HttpTransport({ id: "s2", peers: {} });
  const t3 = new HttpTransport({ id: "s3", peers: {} });

  // Probe whether this environment permits loopback TCP listen + connect.
  try {
    let probed = false;
    await t1.start(() => {
      probed = true;
    });
    t1.setPeerAddress("self", t1.address);
    await t1.send({
      type: "RequestVoteReq",
      protocolVersion: RPC_PROTOCOL_VERSION,
      term: 1,
      from: "s1",
      to: "self",
      lastLogIdx: 0,
      lastLogTerm: 0,
    });
    await new Promise(r => setTimeout(r, 40));
    await t1.stop();
    if (!probed) {
      rmSync(workDir, { recursive: true, force: true });
      t.skip("loopback TCP connect restricted in sandboxed environment");
      return;
    }
  } catch (err) {
    await t1.stop().catch(() => {});
    rmSync(workDir, { recursive: true, force: true });
    if ((err as NodeJS.ErrnoException)?.code === "EPERM" || (err as NodeJS.ErrnoException)?.code === "EACCES") {
      t.skip("loopback TCP socket bind restricted in sandboxed environment");
      return;
    }
    throw err;
  }

  const kv1 = new KVStateMachine();
  const kv2 = new KVStateMachine();
  const kv3 = new KVStateMachine();

  const s1 = new RaftServer({
    id: "s1",
    peers: ["s2", "s3"],
    storage: new FileStorage(path.join(workDir, "s1.json")),
    transport: t1,
    stateMachine: kv1,
    tickIntervalMs: 20,
    electionTimeoutMin: 5,
    electionTimeoutMax: 10,
    heartbeatInterval: 2,
  });
  const s2 = new RaftServer({
    id: "s2",
    peers: ["s1", "s3"],
    storage: new FileStorage(path.join(workDir, "s2.json")),
    transport: t2,
    stateMachine: kv2,
    tickIntervalMs: 20,
    electionTimeoutMin: 5,
    electionTimeoutMax: 10,
    heartbeatInterval: 2,
  });
  const s3 = new RaftServer({
    id: "s3",
    peers: ["s1", "s2"],
    storage: new FileStorage(path.join(workDir, "s3.json")),
    transport: t3,
    stateMachine: kv3,
    tickIntervalMs: 20,
    electionTimeoutMin: 5,
    electionTimeoutMax: 10,
    heartbeatInterval: 2,
  });

  try {
    await Promise.all([s1.start(), s2.start(), s3.start()]);
    // Wire actual ephemeral TCP URLs across all 3 real HTTP servers
    const urls: Record<string, string> = { s1: t1.address, s2: t2.address, s3: t3.address };
    for (const tr of [t1, t2, t3]) {
      for (const [id, url] of Object.entries(urls)) {
        if (id !== tr.id) tr.setPeerAddress(id, url);
      }
    }

    await waitUntil(() => findLeader([s1, s2, s3]) !== undefined, "HTTP cluster elects leader");
    const leader = findLeader([s1, s2, s3])!;
    const r1 = await leader.propose(JSON.stringify({ op: "set", key: "hello", value: "raft-over-http" }));
    assert.equal(r1.ok, true);
    const r2 = await leader.propose(JSON.stringify({ op: "set", key: "nodes", value: "3" }));
    assert.equal(r2.ok, true);

    await waitUntil(
      () => [kv1, kv2, kv3].every(kv => kv.get("hello") === "raft-over-http" && kv.get("nodes") === "3"),
      "all 3 HTTP nodes converge on KV writes",
    );

    // NC-1a (HTTP wire boundary): legacy unversioned / untagged RPCs are rejected with HTTP 400
    const statusCode = await new Promise<number>((resolve, reject) => {
      const target = new URL("/raft/rpc", t1.address);
      const body = JSON.stringify({
        type: "AppendEntriesReq",
        term: 99,
        from: "rogue",
        to: "s1",
        prevLogIdx: 0,
        prevLogTerm: 0,
        entries: [{ term: 99, command: "__raft_noop__" }],
        leaderCommit: 0,
      });
      const req = http.request(
        {
          hostname: target.hostname,
          port: target.port,
          path: target.pathname,
          method: "POST",
          headers: { "content-type": "application/json", "content-length": Buffer.byteLength(body) },
        },
        res => {
          res.resume();
          resolve(res.statusCode ?? 0);
        },
      );
      req.on("error", reject);
      req.end(body);
    });
    assert.equal(statusCode, 400, "HttpTransport must reject unversioned/legacy RPCs with HTTP 400");
    assert.ok(s1.node.currentTerm < 99, "rejected HTTP RPC must not advance receiver term");
  } finally {
    await Promise.all([s1.stop(), s2.stop(), s3.stop()]);
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("Stage 3 failApply(): partial state-machine failure halts node, blocks dirty local reads, and recovery replays only re-established committed prefix", async () => {
  const net = new InMemoryNetwork();
  const s1Storage = new MemoryStorage();
  const s2Storage = new MemoryStorage();
  const s3Storage = new MemoryStorage();

  // State machine for s1 that mutates dirty state BEFORE throwing on command "poison"
  class FaultyKV implements StateMachine<string> {
    map = new Map<string, string>();
    failOnPoison = true;
    apply(cmd: string): string {
      const parsed = JSON.parse(cmd) as { op: string; key: string; value: string };
      // Simulate non-atomic partial mutation right before throwing!
      this.map.set(parsed.key, parsed.value);
      if (parsed.key === "poison" && this.failOnPoison) {
        this.map.set("__dirty_half_written__", "CORRUPT");
        throw new Error("Injected apply() crash after partial mutation");
      }
      return parsed.value;
    }
    snapshot(): string {
      return JSON.stringify([...this.map.entries()]);
    }
    restore(data: string): void {
      this.map = new Map(JSON.parse(data) as [string, string][]);
    }
    reset(): void {
      this.map.clear();
    }
  }

  const sm1 = new FaultyKV();
  const sm2 = new FaultyKV();
  sm2.failOnPoison = false;
  const sm3 = new FaultyKV();
  sm3.failOnPoison = false;

  const s1 = new RaftServer({
    id: "s1",
    initialMembers: ["s1", "s2", "s3"],
    storage: s1Storage,
    transport: new InMemoryTransport("s1", net),
    stateMachine: sm1,
    tickIntervalMs: 12,
    electionTimeoutMin: 4,
    electionTimeoutMax: 7,
    heartbeatInterval: 2,
    rng: () => 0, // bias s1 to win initial election quickly
  });
  const s2 = new RaftServer({
    id: "s2",
    initialMembers: ["s1", "s2", "s3"],
    storage: s2Storage,
    transport: new InMemoryTransport("s2", net),
    stateMachine: sm2,
    tickIntervalMs: 12,
    electionTimeoutMin: 8,
    electionTimeoutMax: 12,
    heartbeatInterval: 2,
  });
  const s3 = new RaftServer({
    id: "s3",
    initialMembers: ["s1", "s2", "s3"],
    storage: s3Storage,
    transport: new InMemoryTransport("s3", net),
    stateMachine: sm3,
    tickIntervalMs: 12,
    electionTimeoutMin: 8,
    electionTimeoutMax: 12,
    heartbeatInterval: 2,
  });

  try {
    await Promise.all([s1.start(), s2.start(), s3.start()]);
    await waitUntil(() => findLeader([s1, s2, s3]) !== undefined, "3-node leader elected");
    const initLeader = findLeader([s1, s2, s3])!;

    // 1. Commit a clean key "good" = "1"
    const ok1 = await initLeader.propose(JSON.stringify({ op: "set", key: "good", value: "1" }));
    assert.equal(ok1.ok, true);
    await waitUntil(() => s1.readState(sm => (sm as FaultyKV).map.get("good")) === "1", "s1 applied good=1");

    // 2. Commit "poison" -> s1's state machine mutates "__dirty_half_written__" and throws!
    //    `failApply()` must halt s1 fail-closed and block readState() from exposing dirty state!
    const poisonRes = await initLeader.propose(JSON.stringify({ op: "set", key: "poison", value: "boom" }), 1500);
    await waitUntil(() => s1.lastError !== null && !s1.isRunning, "s1 halts fail-closed on apply() error");
    assert.equal(s1.node.gatePhase, "halted");
    assert.equal(s1.node.canReadLocalState(), false);
    assert.equal(s1.canReadLocalState, false);
    assert.equal(sm1.map.get("__dirty_half_written__"), "CORRUPT", "internal SM is indeed dirty after throw");
    assert.throws(
      () => s1.readState(sm => (sm as FaultyKV).map.get("__dirty_half_written__")),
      /State machine failure/,
      "readState() MUST refuse to expose dirty application state after failApply()",
    );
    // If initLeader was s2/s3, poison committed on majority {s2, s3}; if initLeader was s1, poisonRes returned ok:false
    if (initLeader.id === "s1") {
      assert.equal(poisonRes.ok, false);
    }

    // 3. Inject an UNCOMMITTED durable entry into s1's WAL tail (simulating a durable-but-uncommitted
    //    command at the next index that a new leader in {s2, s3} will overwrite!).
    const persistedS1 = await s1Storage.load();
    assert.ok(persistedS1 !== null);
    persistedS1.log.push({
      term: persistedS1.currentTerm,
      payload: { tag: "command", command: JSON.stringify({ op: "set", key: "uncommitted_phantom", value: "NEVER_APPLY" }) },
    });
    await s1Storage.save(persistedS1);

    // Let {s2, s3} elect a healthy leader in a higher term and commit a new legitimate write "clean" = "2"
    await waitUntil(() => findLeader([s2, s3]) !== undefined, "{s2, s3} elects healthy leader");
    const healthyLeader = findLeader([s2, s3])!;
    const ok2 = await healthyLeader.propose(JSON.stringify({ op: "set", key: "clean", value: "2" }));
    assert.equal(ok2.ok, true);

    // 4. Fix s1's state machine bug and restart s1 -> start() MUST reset dirty SM, replay ONLY
    //    the re-established committed prefix, overwrite the uncommitted phantom entry, and NEVER apply it!
    sm1.failOnPoison = false;
    await s1.start();
    assert.equal(s1.canReadLocalState, true);
    assert.equal(
      s1.readState(sm => (sm as FaultyKV).map.get("__dirty_half_written__")),
      undefined,
      "dirty state must be wiped on recovery",
    );
    assert.equal(
      s1.readState(sm => (sm as FaultyKV).map.get("uncommitted_phantom")),
      undefined,
      "startup must NOT apply uncommitted WAL tail entries",
    );
    await waitUntil(
      () => s1.canReadLocalState && s1.readState(sm => (sm as FaultyKV).map.get("clean")) === "2",
      "recovered s1 catches up to healthy leader",
    );
    assert.equal(s1.readState(sm => (sm as FaultyKV).map.get("good")), "1");
    assert.equal(s1.readState(sm => (sm as FaultyKV).map.get("clean")), "2");
    assert.equal(
      s1.readState(sm => (sm as FaultyKV).map.get("uncommitted_phantom")),
      undefined,
      "overwritten uncommitted WAL entry must NEVER have been applied",
    );
  } finally {
    await Promise.all([s1.stop(), s2.stop(), s3.stop()]);
  }
});

test("Theorem 8 ambiguous persistence failure: post-rename EIO halts node with zero effects, and restart safely recovers from new WAL", async () => {
  const net = new InMemoryNetwork();
  const baseStorage = new MemoryStorage();
  let failAfterWrite = false;

  // Simulates dirFh.sync() EIO AFTER atomic rename() has already durably persisted nextDurable to disk!
  const ambiguousStorage: RaftStorage = {
    load: () => baseStorage.load(),
    async save(state: PersistedState): Promise<void> {
      await baseStorage.save(state);
      if (failAfterWrite) {
        const err = Object.assign(new Error("EIO: directory fsync failed after rename"), { code: "EIO" });
        throw err;
      }
    },
  };

  const kv1 = new KVStateMachine();
  const s1 = new RaftServer({
    id: "s1",
    initialMembers: ["s1"],
    storage: ambiguousStorage,
    transport: new InMemoryTransport("s1", net),
    stateMachine: kv1,
    tickIntervalMs: 12,
    electionTimeoutMin: 2,
    electionTimeoutMax: 2,
    heartbeatInterval: 2,
  });

  try {
    await s1.start();
    await waitUntil(() => s1.isRunning && s1.node.role === "leader", "single-node leader elected");
    const r1 = await s1.propose(JSON.stringify({ op: "set", key: "k1", value: "v1" }));
    assert.equal(r1.ok, true);

    // Inject post-rename EIO on k2: disk NOW holds nextDurable (with k2), yet save() throws!
    failAfterWrite = true;
    const r2 = await s1.propose(JSON.stringify({ op: "set", key: "k2", value: "v2" }), 500);
    assert.equal(r2.ok, false, "ambiguous persistence error must fail client proposal");
    assert.match(r2.error ?? "", /Persistence failure.*EIO/);
    assert.equal(s1.isRunning, false);
    assert.equal(s1.node.gatePhase, "halted");
    assert.equal(s1.canReadLocalState, false, "halted node must refuse local reads");
    // In-memory state machine NEVER applied k2 before halting!
    assert.equal(kv1.get("k2"), undefined);

    // Clear disk fault and recover from disk (which holds nextDurable): recovers k1 AND k2 cleanly!
    failAfterWrite = false;
    await s1.start();
    await waitUntil(
      () => s1.isRunning && s1.node.role === "leader" && s1.readState(sm => (sm as KVStateMachine).get("k2")) === "v2",
      "recovered leader replays new WAL cleanly",
    );
    assert.equal(s1.readState(sm => (sm as KVStateMachine).get("k1")), "v1");
    assert.equal(s1.readState(sm => (sm as KVStateMachine).get("k2")), "v2");
  } finally {
    await s1.stop();
  }
});

test("NC-4 (negative control): skipping reset on in-place restart with snapshotIndex === 0 duplicates non-idempotent effects; RaftServer prevents it", async () => {
  // Faulty driver that skips reset/initial-snapshot restore on in-place restart MUST duplicate effects
  // and diverge from the independent reference count (proving NC-4 detects the bug!).
  let buggyCount = 0;
  const applyInc = (cmd: string) => {
    if (cmd === "inc") buggyCount += 1;
    return buggyCount;
  };
  const committedLog = [commandEntry(1, "inc")];
  // Run 1: apply committed log from index 1 -> count = 1
  for (const e of committedLog) if (e.payload.tag === "command") applyInc(e.payload.command);
  assert.equal(buggyCount, 1);
  // Buggy in-place restart (snapshotIndex === 0) replays without resetting -> count becomes 2 != 1!
  for (const e of committedLog) if (e.payload.tag === "command") applyInc(e.payload.command);
  assert.notEqual(buggyCount, 1, "NC-4: skipping reset on snapshotIndex===0 duplicates effects");
  assert.equal(buggyCount, 2);

  // Real RaftServer with non-idempotent HistoryStateMachine (with NO reset() method) prevents duplication!
  const net = new InMemoryNetwork();
  const storage = new MemoryStorage();
  const history: { index: number; command: string }[] = [];
  const historySm: StateMachine<number> = {
    apply(command: string, index: number): number {
      history.push({ index, command });
      return history.length;
    },
    snapshot(): string {
      return JSON.stringify(history);
    },
    restore(data: string): void {
      history.length = 0;
      history.push(...(JSON.parse(data) as { index: number; command: string }[]));
    },
  };

  const s1 = new RaftServer<number>({
    id: "s1",
    initialMembers: ["s1"],
    storage,
    transport: new InMemoryTransport("s1", net),
    stateMachine: historySm,
    tickIntervalMs: 12,
    electionTimeoutMin: 2,
    electionTimeoutMax: 2,
    heartbeatInterval: 2,
  });

  try {
    await s1.start();
    await waitUntil(() => s1.isRunning && s1.node.role === "leader", "history leader elected");
    const r1 = await s1.propose("A");
    assert.equal(r1.ok, true);
    assert.deepEqual(history, [{ index: r1.index!, command: "A" }]);

    // Restart in-place with snapshotIndex === 0 -> exact index-preserving history without duplicates!
    await s1.stop();
    await s1.start();
    await waitUntil(() => s1.isRunning && s1.node.role === "leader" && s1.node.lastApplied >= r1.index!, "restarted leader replays");
    assert.deepEqual(history, [{ index: r1.index!, command: "A" }], "RaftServer must reset cleanly and never duplicate effects");
  } finally {
    await s1.stop();
  }
});

test("RaftServer fail-closed second layer: internal transition exception in propose() halts server, blocks reads, stops RPCs, and recovers from storage", async () => {
  const net = new InMemoryNetwork();
  const storage = new MemoryStorage();
  const kv = new KVStateMachine();
  const errors: Error[] = [];

  const s1 = new RaftServer({
    id: "s1",
    initialMembers: ["s1"],
    storage,
    transport: new InMemoryTransport("s1", net),
    stateMachine: kv,
    tickIntervalMs: 12,
    electionTimeoutMin: 2,
    electionTimeoutMax: 2,
    heartbeatInterval: 2,
    onError: err => errors.push(err),
  });

  try {
    await s1.start();
    await waitUntil(() => s1.isRunning && s1.node.role === "leader", "s1 elected");
    assert.equal((await s1.propose(JSON.stringify({ op: "set", key: "k1", value: "v1" }))).ok, true);

    // Inject a Stage 1 exception during propose() via toPersistedState
    (s1.node as unknown as { toPersistedState: () => never }).toPersistedState = () => {
      throw new Error("injected propose persist serialization failure");
    };
    const bad = await s1.propose(JSON.stringify({ op: "set", key: "k2", value: "v2" }));
    assert.equal(bad.ok, false);
    assert.match(bad.error ?? "", /Consensus failure/);
    assert.equal(s1.isRunning, false, "RaftServer must fail closed after consensus exception");
    assert.equal(s1.node.gatePhase, "halted");
    assert.equal(s1.canReadLocalState, false);
    assert.throws(() => s1.readState(sm => (sm as KVStateMachine).get("k1")), /Consensus failure|unavailable|halted/i);
    assert.ok(errors.some(e => e.message.includes("injected propose persist serialization failure")));

    // Restart cleanly from storage -> k1 recovered, k2 never persisted, new writes succeed
    await s1.start();
    await waitUntil(
      () => s1.isRunning && s1.node.role === "leader" && s1.canReadLocalState && kv.get("k1") === "v1",
      "s1 recovered from storage after consensus failure",
    );
    assert.equal(s1.readState(sm => (sm as KVStateMachine).get("k1")), "v1");
    assert.equal(s1.readState(sm => (sm as KVStateMachine).get("k2")), undefined);
    assert.equal((await s1.propose(JSON.stringify({ op: "set", key: "k3", value: "v3" }))).ok, true);
    assert.equal(s1.readState(sm => (sm as KVStateMachine).get("k3")), "v3");
  } finally {
    await s1.stop();
  }
});

test("ISSUES.md P2: reused log index across leadership terms clears superseded waiter and old timeout callback cannot evict replacement", async () => {
  const net = new InMemoryNetwork();
  const kvs = new Map<string, KVStateMachine>();
  const servers: RaftServer[] = [];

  for (const id of ["s1", "s2", "s3"]) {
    const kv = new KVStateMachine();
    kvs.set(id, kv);
    servers.push(
      new RaftServer({
        id,
        initialMembers: ["s1", "s2", "s3"],
        storage: new MemoryStorage(),
        transport: new InMemoryTransport(id, net),
        stateMachine: kv,
        tickIntervalMs: 8,
        // s1 election = 160ms; s2/s3 lease = 80ms (< 160ms) & election = 320ms (> 160ms)
        electionTimeoutMin: id === "s1" ? 20 : 10,
        electionTimeoutMax: id === "s1" ? 20 : 40,
        heartbeatInterval: 4,
        preVote: true,
        rng: () => (id === "s2" ? 0.85 : 0.99),
      }),
    );
  }
  const [s1, s2, s3] = servers;

  // Capture proposal timeout callbacks deterministically (no wall-clock deadline races).
  const CONTROLLED_TIMEOUT_MS = 123_456;
  const origSetTimeout = globalThis.setTimeout;
  const origClearTimeout = globalThis.clearTimeout;
  const captured: { cb: () => void; handle: ReturnType<typeof setTimeout>; cleared: boolean }[] = [];

  globalThis.setTimeout = ((fn: (...args: unknown[]) => void, ms?: number, ...args: unknown[]) => {
    if (ms === CONTROLLED_TIMEOUT_MS && typeof fn === "function") {
      const handle = origSetTimeout(() => {}, 60_000);
      captured.push({ cb: () => fn(...args), handle, cleared: false });
      return handle;
    }
    return origSetTimeout(fn, ms, ...args);
  }) as typeof setTimeout;

  globalThis.clearTimeout = ((id: ReturnType<typeof setTimeout> | undefined) => {
    const rec = captured.find(c => c.handle === id);
    if (rec) rec.cleared = true;
    return origClearTimeout(id);
  }) as typeof clearTimeout;

  try {
    await Promise.all(servers.map(s => s.start()));
    await waitUntil(() => s1.node.role === "leader" && s1.node.commitIndex >= 1, "s1 elected leader in term 1");
    await waitUntil(() => s2.node.commitIndex >= 1 && s3.node.commitIndex >= 1, "initial no-op replicated");
    const baseLen = s1.node.lastLogIndex();

    // 1. Isolate s1 and propose 3 uncommitted commands at indices baseLen+1..baseLen+3 using controlled timers.
    net.isolate("s1");
    const p1 = s1.propose(JSON.stringify({ op: "set", key: "old1", value: "1" }), CONTROLLED_TIMEOUT_MS);
    const p2 = s1.propose(JSON.stringify({ op: "set", key: "old2", value: "2" }), CONTROLLED_TIMEOUT_MS);
    const p3 = s1.propose(JSON.stringify({ op: "set", key: "old3", value: "3" }), CONTROLLED_TIMEOUT_MS);
    const reusedIdx = baseLen + 3;
    await waitUntil(() => s1.node.lastLogIndex() === reusedIdx && captured.length === 3, "s1 appended 3 uncommitted entries");
    const oldTimer3 = captured[2];
    assert.equal(oldTimer3.cleared, false);

    // 2. {s2, s3} elect a term-2 leader and commit baseLen+1; heal s1 so s1 truncates back to baseLen+1.
    await waitUntil(
      () => findLeader([s2, s3]) !== undefined && findLeader([s2, s3])!.node.commitIndex >= baseLen + 1,
      "{s2,s3} elect term-2 leader and commit baseLen+1",
    );
    const term2Leader = findLeader([s2, s3])!;
    const otherFollower = term2Leader.id === "s2" ? s3 : s2;
    net.heal();
    await waitUntil(
      () => s1.node.role === "follower" && s1.node.lastLogIndex() === baseLen + 1 && s1.node.commitIndex >= baseLen + 1,
      "s1 truncated back to baseLen+1",
    );

    // 3. Stop term2Leader and let s1 win leadership with otherFollower (appending & committing no-op at baseLen+2).
    await term2Leader.stop();
    await waitUntil(
      () => s1.node.role === "leader" && s1.node.commitIndex >= baseLen + 2,
      "s1 re-elected leader and commits no-op at baseLen+2",
    );
    assert.equal(s1.node.lastLogIndex(), baseLen + 2);
    assert.equal(oldTimer3.cleared, false, "old waiter at reusedIdx must still be armed before index reuse");

    // 4. Hold AppendEntriesResp for reusedIdx so the replacement waiter stays pending while we invoke oldTimer3.cb().
    const heldResps: RaftMessage[] = [];
    let holdReusedAck = true;
    const origDeliver = net.deliver.bind(net);
    net.deliver = (msg: RaftMessage) => {
      if (holdReusedAck && msg.type === "AppendEntriesResp" && msg.success && msg.matchIdx >= reusedIdx) {
        heldResps.push(msg);
        return;
      }
      origDeliver(msg);
    };

    const replacement = s1.propose(JSON.stringify({ op: "set", key: "winner", value: "yes" }), 2000);
    await waitUntil(() => s1.node.lastLogIndex() === reusedIdx, "replacement appended at exact reusedIdx");

    // Superseded waiter p3 must be cleared and rejected immediately when reusedIdx is overwritten.
    assert.equal(oldTimer3.cleared, true, "reusing propIndex must clear superseded proposal timer");
    const oldRes3 = await p3;
    assert.equal(oldRes3.ok, false);
    assert.match(oldRes3.error ?? "", /overwritten/i);

    // Explicitly fire the old timer callback after the replacement waiter is registered:
    // the identity check must prevent it from deleting the replacement waiter.
    oldTimer3.cb();

    // Release delayed acks so replacement commits and resolves cleanly.
    holdReusedAck = false;
    net.deliver = origDeliver;
    for (const m of heldResps) origDeliver(m);

    const repRes = await replacement;
    assert.equal(repRes.ok, true, `replacement proposal must succeed, got: ${repRes.error}`);
    assert.equal(repRes.index, reusedIdx);
    await waitUntil(
      () => kvs.get("s1")!.get("winner") === "yes" && kvs.get(otherFollower.id)!.get("winner") === "yes",
      "replacement applied on surviving majority",
    );
    const [r1, r2] = await Promise.all([p1, p2]);
    assert.equal(r1.ok, false);
    assert.equal(r2.ok, false);
  } finally {
    globalThis.setTimeout = origSetTimeout;
    globalThis.clearTimeout = origClearTimeout;
    for (const c of captured) origClearTimeout(c.handle);
    await Promise.all(servers.map(s => s.stop()));
  }
});
