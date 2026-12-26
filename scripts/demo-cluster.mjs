/**
 * Live Multi-Process OS Demo for `raft-lemmascript`!
 *
 * Spawns REAL independent Node.js OS processes (`src/kv-cli.ts`) communicating
 * over real loopback TCP/HTTP sockets with crash-safe `FileStorage` WAL files:
 *   1. Boots 3 OS processes (s1, s2, s3) -> elects a leader over real HTTP.
 *   2. Writes 7 KV keys via HTTP PUT -> triggers automatic §7 snapshot compaction!
 *   3. Sends real `SIGKILL` to the leader OS process!
 *   4. Watches surviving processes elect a new leader and commit more keys.
 *   5. Restarts the killed OS process strictly from its disk WAL file -> recovers!
 *   6. Spawns a brand-new 4th OS process (s4) and live-reconfigures `{s1,s2,s3} -> {s2,s3,s4}`
 *      via §6 Joint Consensus + `InstallSnapshot`, kills s1, and proves `{s2,s3,s4}` serves writes!
 */

import { spawn } from "node:child_process";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";

const workDir = mkdtempSync(path.join(tmpdir(), "raft-ls-demo-"));
const portOffset = Math.floor(Math.random() * 1000) * 10;
const baseRpc = 20000 + portOffset;
const baseClient = 30000 + portOffset;

const procs = new Map();

function rpcUrl(idx) {
  return `http://127.0.0.1:${baseRpc + idx}`;
}

function clientUrl(idx) {
  return `http://127.0.0.1:${baseClient + idx}`;
}

function startNode(idx, peerIndices, extraFlags = []) {
  const id = `s${idx}`;
  const peersArg = peerIndices.map(p => `s${p}=${rpcUrl(p)}`).join(",");
  const dataFile = path.join(workDir, `${id}.raft.json`);
  const child = spawn(
    process.execPath,
    [
      "--import",
      "tsx",
      "src/kv-cli.ts",
      `--id=${id}`,
      `--port=${baseRpc + idx}`,
      `--client-port=${baseClient + idx}`,
      `--peers=${peersArg}`,
      `--data=${dataFile}`,
      "--snapshot-threshold=5",
      ...extraFlags,
    ],
    { stdio: ["ignore", "pipe", "pipe"] },
  );
  procs.set(idx, child);
  return child;
}

async function fetchJson(url, init) {
  try {
    const res = await fetch(url, init);
    const text = await res.text();
    return { status: res.status, data: text ? JSON.parse(text) : null };
  } catch {
    return null;
  }
}

async function waitUntil(fn, label, timeoutMs = 8000) {
  const deadline = Date.now() + timeoutMs;
  while (Date.now() < deadline) {
    const val = await fn();
    if (val) return val;
    await new Promise(r => setTimeout(r, 80));
  }
  throw new Error(`Timed out waiting for: ${label}`);
}

async function findLeader(indices) {
  for (const idx of indices) {
    const res = await fetchJson(`${clientUrl(idx)}/status`);
    if (res?.status === 200 && res.data?.role === "leader") {
      return { idx, status: res.data };
    }
  }
  return null;
}

async function run() {
  console.log(`\n=== raft-lemmascript: Live Multi-Process OS Cluster Demo ===`);
  console.log(`WAL directory: ${workDir}\n`);

  // 1. Boot 3 real OS processes with explicit bootstrap voter set
  console.log("1. Spawning 3 independent Node processes: s1, s2, s3...");
  startNode(1, [2, 3], ["--initial-members=s1,s2,s3"]);
  startNode(2, [1, 3], ["--initial-members=s1,s2,s3"]);
  startNode(3, [1, 2], ["--initial-members=s1,s2,s3"]);

  const l1 = await waitUntil(() => findLeader([1, 2, 3]), "initial leader election");
  console.log(`   -> Leader elected: s${l1.idx} (term ${l1.status.term}, PID ${procs.get(l1.idx).pid})`);

  // 2. Write 7 KV entries (triggering §7 automatic snapshot compaction!)
  console.log("\n2. Writing 7 KV keys via HTTP PUT (snapshot-threshold = 5)...");
  for (let i = 1; i <= 7; i++) {
    const put = await fetchJson(`${clientUrl(l1.idx)}/kv/k${i}`, { method: "PUT", body: `value-${i}` });
    if (put?.status !== 200) throw new Error(`PUT k${i} failed: ${JSON.stringify(put)}`);
  }
  await waitUntil(async () => {
    for (const idx of [1, 2, 3]) {
      const r = await fetchJson(`${clientUrl(idx)}/kv/k7`);
      if (r?.status !== 200 || r.data?.value !== "value-7") return false;
    }
    return true;
  }, "all 3 processes replicate k1..k7");

  for (const idx of [1, 2, 3]) {
    const st = (await fetchJson(`${clientUrl(idx)}/status`)).data;
    console.log(
      `   s${idx}: role=${st.role.padEnd(8)} term=${st.term} commit=${st.commitIndex} snapshot=#${st.snapshotIndex} logSuffix=${st.logLength}`,
    );
  }

  // 3. SIGKILL the leader OS process!
  const killedIdx = l1.idx;
  const killedPid = procs.get(killedIdx).pid;
  console.log(`\n3. Sending SIGKILL to leader s${killedIdx} (PID ${killedPid})!`);
  procs.get(killedIdx).kill("SIGKILL");
  procs.delete(killedIdx);

  const survivors = [1, 2, 3].filter(i => i !== killedIdx);
  const l2 = await waitUntil(() => findLeader(survivors), "new leader election after SIGKILL");
  console.log(`   -> Surviving majority elected new leader: s${l2.idx} (term ${l2.status.term})`);

  // 4. Write while leader is dead
  await fetchJson(`${clientUrl(l2.idx)}/kv/after_kill`, { method: "PUT", body: "survived-sigkill" });
  console.log(`   -> Committed after_kill="survived-sigkill" on {${survivors.map(i => `s${i}`).join(", ")}}`);

  // 5. Restart killed node strictly from its FileStorage WAL file
  console.log(`\n4. Restarting s${killedIdx} as a fresh OS process loading ONLY from ${killedIdx === 1 ? "s1" : `s${killedIdx}`}.raft.json...`);
  startNode(killedIdx, survivors, ["--initial-members=s1,s2,s3"]);
  await waitUntil(async () => {
    const r = await fetchJson(`${clientUrl(killedIdx)}/kv/after_kill`);
    return r?.status === 200 && r.data?.value === "survived-sigkill";
  }, `restarted s${killedIdx} recovers & catches up`);
  console.log(`   -> s${killedIdx} reloaded from disk WAL and caught up to after_kill="survived-sigkill"!`);

  // 6. Live §6 Joint-Consensus reconfiguration: {s1, s2, s3} -> {s2, s3, s4}
  console.log("\n5. Spawning brand-new 4th OS process s4 (--join, empty WAL) and running §6 Joint Consensus {s1,s2,s3} -> {s2,s3,s4}...");
  startNode(4, [1, 2, 3], ["--join"]);
  await waitUntil(() => fetchJson(`${clientUrl(4)}/status`), "s4 HTTP ready");

  // Register s4's TCP/HTTP peer address across all existing nodes
  for (const idx of [1, 2, 3]) {
    await fetchJson(`${clientUrl(idx)}/cluster/peers`, {
      method: "POST",
      body: JSON.stringify({ urls: { s4: rpcUrl(4) } }),
    });
  }

  const curLeader = await waitUntil(() => findLeader([1, 2, 3]), "leader for reconfiguration");
  const reconf = await fetchJson(`${clientUrl(curLeader.idx)}/cluster/reconfigure`, {
    method: "POST",
    body: JSON.stringify({ members: ["s2", "s3", "s4"], urls: { s4: rpcUrl(4) } }),
  });
  if (reconf?.status !== 200) throw new Error(`Reconfigure failed: ${JSON.stringify(reconf)}`);

  await waitUntil(async () => {
    const st4 = (await fetchJson(`${clientUrl(4)}/status`))?.data;
    const kv4 = (await fetchJson(`${clientUrl(4)}/kv/after_kill`))?.data;
    return (
      st4 &&
      !st4.config.inJoint &&
      st4.config.oldMembers.join(",") === "s2,s3,s4" &&
      kv4?.value === "survived-sigkill"
    );
  }, "s4 joins via InstallSnapshot + commits C_new = {s2,s3,s4}");

  console.log("   -> s4 received InstallSnapshot + committed C_new = [s2, s3, s4]!");

  // Kill removed s1 and prove {s2, s3, s4} serves writes!
  console.log("\n6. Stopping removed process s1 and writing to new cluster {s2, s3, s4}...");
  procs.get(1)?.kill("SIGKILL");
  procs.delete(1);

  const l3 = await waitUntil(() => findLeader([2, 3, 4]), "leader in C_new = {s2,s3,s4}");
  await fetchJson(`${clientUrl(l3.idx)}/kv/cluster_v2`, { method: "PUT", body: "joint-consensus-live" });
  await waitUntil(async () => {
    for (const idx of [2, 3, 4]) {
      const r = await fetchJson(`${clientUrl(idx)}/kv/cluster_v2`);
      if (r?.status !== 200 || r.data?.value !== "joint-consensus-live") return false;
    }
    return true;
  }, "all C_new processes replicate cluster_v2");
  console.log(`   -> Committed cluster_v2="joint-consensus-live" across {s2, s3, s4} (leader s${l3.idx})!`);
  console.log("\n=== Demo complete: 100% real OS processes, TCP/HTTP, fsync WAL, §7 Snapshots, §6 Joint Consensus ===\n");
}

try {
  await run();
} finally {
  for (const child of procs.values()) {
    child.kill("SIGKILL");
  }
  rmSync(workDir, { recursive: true, force: true });
}
