# `raft-lemmascript` — Verified Raft Consensus Implementation in TypeScript

A complete, runnable TypeScript Raft consensus library and replicated KV store built on [**LemmaScript**](https://github.com/midspiral/LemmaScript) + [**`lemmascript-quint`**](https://github.com/midspiral/lemmascript-quint) + [**Quint**](https://quint-lang.org/).

Covers all four capabilities tracked on [`raft.github.io/#implementations`](https://raft.github.io/#implementations):

| Capability | Status | Implementation & Verification |
|---|---|---|
| **Leader Election & Log Replication (§5)** | ✅ Complete | Sans-I/O [`RaftNode`](src/node.ts) (`nextIndex[]` conflict backtracking, randomized timeouts, heartbeats, `lastApplied`, Figure 8 commit rule) backed by Dafny-verified [`src/raft.ts`](src/raft.ts) |
| **Persistence (Crash-Safe Storage)** | ✅ Complete | Pluggable [`RaftStorage`](src/storage.ts) + atomic [`FileStorage`](src/storage.ts) (`tmp` + `fsync` + `rename` + dir `fsync`), strictly enforcing **persist-before-send** in [`RaftServer`](src/server.ts) |
| **Log Compaction / Snapshots (§7)** | ✅ Complete | Verified offset-translated log math (`compactLogSuffix`, `canCompactLog`, `canAcceptSnapshot`, `installSnapshotSuffix` Step 6 retention) + [`InstallSnapshot`](src/node.ts) + [`specs/raft_snapshot.qnt`](specs/raft_snapshot.qnt) |
| **Dynamic Membership Changes (§6)** | ✅ Complete | Verified Joint Consensus ($C_{\text{old}} \to C_{\text{old,new}} \to C_{\text{new}}$) dual-quorum math (`isJointQuorum`, `canStartConfigChange`, `computeJointCommitIndex`) + [`specs/raft_membership.qnt`](specs/raft_membership.qnt) |
| **Real Networking & Replicated KV** | ✅ Complete | Zero-dependency [`HttpTransport`](src/transport.ts) (`node:http`), [`KVStateMachine`](src/kv.ts) (`set`/`del`/`cas`), and runnable multi-process CLI ([`src/kv-cli.ts`](src/kv-cli.ts)) |

New to Raft or wondering what the point of combining LemmaScript, `lemmascript-quint`, and Quint is? Start with **[TUTORIAL.md](TUTORIAL.md)** (15-minute hands-on walkthrough, zero Raft background assumed). Also see:
- **[LIMITATIONS.md](LIMITATIONS.md)** — upfront list of omitted features (§6.3 client dedup, §6.4 `ReadIndex`, Pre-Vote, chunked snapshots), storage/HTTP trade-offs, and exact verification boundaries (what is proved vs. simulated vs. only tested).
- **[DESIGN.md](DESIGN.md)** — four-layer architecture, contract mutation table, and trust boundary.
- **[RETROSPECTIVE.md](RETROSPECTIVE.md)** — honest account of what each layer actually caught (and missed) while building this repo.

## Two Live Demos

### 1. Interactive Browser Demo (Live Replicated KV Cluster + Figure 8 Mutant)

```sh
npm install
npm run dev
```

Open the local URL printed by Vite for two tabs:
- **Live Replicated KV Cluster:** Runs real async [`RaftServer`](src/server.ts) + [`RaftNode`](src/node.ts) + [`KVStateMachine`](src/kv.ts) nodes directly in the browser with real election timers, `PUT`/`DEL`/burst writes, **Kill / Restart from WAL**, **Isolate / Heal Partitions**, automatic **§7 Snapshot Compaction + `InstallSnapshot`**, and 1-click **§6 Joint-Consensus Reconfiguration** (`{s2,s3,s4}` or 5-node scale-out).
- **Protocol Proof Playbooks:** Step through **Raft Figure 8 (§5.4.2)** with a live **`Figure 8 Rule: ON / OFF`** toggle to watch `Leader Completeness` and `State Machine Safety` break in real time, plus **Reordered AppendEntries (§5.3)** and **Stale Leader Fencing**.

### 2. Real Multi-Process OS Cluster Demo (`SIGKILL`, Disk WAL, §7 Snapshots, §6 Reconfiguration)

Run a single command to spawn **4 real Node.js OS processes** communicating over loopback TCP/HTTP with `FileStorage` WAL files on disk, `SIGKILL` the leader process, watch failover & disk-WAL recovery, and dynamically reconfigure `{s1,s2,s3} → {s2,s3,s4}` live:

```sh
npm run demo:cluster
```

Or run nodes manually in separate terminals:

```sh
npm run kv:node -- --id=s1 --port=7001 --client-port=8001 --peers=s2=http://127.0.0.1:7002,s3=http://127.0.0.1:7003 --data=.data/s1.raft.json
npm run kv:node -- --id=s2 --port=7002 --client-port=8002 --peers=s1=http://127.0.0.1:7001,s3=http://127.0.0.1:7003 --data=.data/s2.raft.json
npm run kv:node -- --id=s3 --port=7003 --client-port=8003 --peers=s1=http://127.0.0.1:7001,s2=http://127.0.0.1:7002 --data=.data/s3.raft.json
```

Check status, write to the leader, `kill -9` the leader, restart it from its WAL file, or dynamically reconfigure membership:

```sh
curl http://127.0.0.1:8001/status
curl -X PUT http://127.0.0.1:8001/kv/greeting -d "hello-raft"
curl http://127.0.0.1:8002/kv/greeting
curl -X POST http://127.0.0.1:8001/cluster/reconfigure -d '{"members":["s2","s3","s4"],"urls":{"s4":"http://127.0.0.1:7004"}}'
```

## Verification Highlights

1. **Unbounded Dafny Proofs ([`src/raft.ts`](src/raft.ts) + [`src/raft.dfy`](src/raft.dfy) — `107 verified, 0 errors`, zero axioms):**
   - Constructive Unbounded Quorum Intersection (`findQuorumOverlap`) and Joint-Quorum Intersection (`jointQuorum_intersects_both`) for all $N \ge 1$.
   - Safe `AppendEntries` reconciliation (`mergeLog` + `mergeLog_preserves_committed`) for all $L \ge 0$.
   - Snapshot offset indexing, compaction bounds, Step 6 suffix retention, `nextIndex` backtracking, and Figure 8 + Joint-Consensus commit rules.
2. **Three Multi-Node Quint Specs ([`specs/raft.qnt`](specs/raft.qnt), [`specs/raft_snapshot.qnt`](specs/raft_snapshot.qnt), [`specs/raft_membership.qnt`](specs/raft_membership.qnt)):**
   - 5/5 `quint test` scenarios, 3,200 simulated traces across 4 protocol modules, 0 violations, **12/12 non-vacuity witnesses** reached.
3. **Contract Mutation Suite (`npm run test:mutate` — 18 safety clauses killed, 0 runtime errors):**
   - Automatically rediscovers **Raft Figure 8 (§5.4.2)** (`canCommitIndex[0.1]` & `canCommitJointIndex[0.1]`), **§6 Disjoint-Majorities Split Brain** (`isJointQuorum[0.0]` & `[0.1]`), and **§7 Uncommitted Compaction & Stale Snapshots** (`canCompactLog[0.1]`, `canAcceptSnapshot[0.0]` & `[0.2]`).
4. **Dual `quint-connect` MBT + Real Multi-Node Integration Tests:**
   - `test/mbt.ts`: 60 traces / **2,160 steps** against `RaftCluster`.
   - `test/mbt-node.ts`: 60 traces / **2,160 steps** against 3 real sans-I/O `RaftNode` + `MemoryStorage` instances (reloading from storage on every `restart`).
   - `test/integration.test.ts`: Real `FileStorage` + `HttpTransport` (`node:http`) 3-node & 4-node KV cluster surviving leader crashes, disk reload, partitions, automatic §7 snapshotting + `InstallSnapshot`, live §6 joint-consensus reconfiguration, and persist-before-send verification.

## Commands

```sh
npm run dev           # Interactive Raft & Figure 8 visualizer (Vite)
npm run build         # Typecheck + production bundle
npm run verify:core   # Dafny verification of src/raft.ts (107 VCs, 0 errors)
npm run quint:check   # lemmascript-quint check + all 3 Quint specs (§5, §7, §6) + 12 witnesses
npm test              # Unit, quorum scaling (N=1..51), FileStorage + HttpTransport integration tests
npm run test:mbt      # Dual quint-connect MBT (RaftCluster + real RaftNode, 4,320 total steps)
npm run test:mutate   # Full 3-spec contract mutation suite (Figure 8 + §7 Snapshots + §6 Split-Brain)
npm run verify:all    # Everything end-to-end
```
