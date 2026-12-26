# Tutorial: Understanding Raft — and Why `LemmaScript + lemmascript-quint` Exists

If you haven't studied Raft before (or aren't sure why this repo has Dafny proofs, four Quint specs, mutation tests, *and* a multi-process HTTP server), start here. You don't need any prior background in distributed consensus.

By the end of this 15-minute walkthrough, you will:
1. Understand what problem Raft solves and **see why tiny 1-line mistakes silently corrupt data**.
2. Run a real 4-process replicated key-value store that survives `SIGKILL`, disk crashes, and live membership changes.
3. Break Raft on purpose in the browser to **watch the famous "Figure 8" bug happen live**.
4. See how **LemmaScript**, **`lemmascript-quint`**, **Quint**, and **integration tests** each catch a different class of bug that slips past the others.

---

## 0. What problem does Raft solve? (In 60 seconds)

Suppose you have a small key-value database (`key → value`) storing something important — cluster config, locks, account balances, or feature flags.

- Put it on **1 server**: simple, fast, but if that machine crashes or loses power, you are down (or lose data).
- Put copies on **3 servers (`s1`, `s2`, `s3`)**: now you survive a crash, *but* you just invented distributed systems' hardest problem:
  - What if `s1` receives `x = 1` while `s2` receives `x = 2`? Which one won?
  - What if the network splits so `s1` is cut off, still thinks it's the leader, and accepts writes while `{s2, s3}` elect a new leader?
  - What if a server crashes mid-write, or an old network packet arrives 5 minutes late out of order?
  - What if the log grows forever (disk fills up), or you need to swap out dead server `s1` for a brand-new server `s4` without downtime?

**Raft** is the consensus algorithm that solves all four problems (it powers `etcd` inside Kubernetes, CockroachDB, TiKV, Consul, and many distributed databases). Its promise is simple:

> **Make 3 or 5 unreliable machines behave like one single, crash-proof log of commands — as long as a majority is alive.**

To keep that promise, Raft relies on a handful of deceptively subtle rules across three parts of the Raft paper:
- **§5 Core Consensus:** leader election (terms, single vote per term, log freshness), log replication (never truncate a longer matching suffix on a reordered packet), and **Figure 8** (a leader may *never* directly commit an entry from a previous term, even if it is already on a majority of servers!).
- **§6 Membership Changes (Joint Consensus):** moving from `{s1, s2, s3}` to `{s2, s3, s4}` requires an intermediate **joint** phase needing a majority of *both* the old and new sets — otherwise two disjoint majorities (`{s1, s2}` and `{s4, s5}`) elect **two leaders in the same term**.
- **§7 Log Compaction (Snapshots):** truncating old log entries into a snapshot without ever compacting *uncommitted* entries or overwriting newer committed state.

Every one of those rules is easy to accidentally weaken by one line — and ordinary unit tests almost never catch the resulting multi-step failure. That is the exact point of this project.

---

## 1. Feel it first: Run the two live demos

Before reading any proofs, run the real Raft implementation and watch it work (and break).

### Demo A: Real 4-process OS cluster (`SIGKILL`, disk WAL, live reconfiguration)

From `raft-lemmascript/`:

```sh
npm run demo:cluster
```

Watch what happens over ~4 seconds across **4 real Node.js OS processes** talking over real loopback TCP/HTTP sockets with `fsync`ed WAL files on disk:
1. **`s1`, `s2`, `s3` boot** and elect a leader over HTTP.
2. **7 KV writes (`k1..k7`) are committed** — and because `snapshot-threshold=5`, every node automatically compacts entries `1..4` into a snapshot (`snapshot=#4 logSuffix=3`).
3. **The script sends a real `SIGKILL` to the leader process** — zero graceful shutdown.
4. **The surviving 2 processes elect a new leader** in Term 2 and commit `after_kill="survived-sigkill"`.
5. **The killed node restarts as a brand-new OS process** loading *only* its `.raft.json` disk WAL file, and catches up automatically.
6. **A brand-new 4th process `s4` starts with an empty disk.** The leader runs §6 Joint Consensus (`{s1,s2,s3} → {s2,s3,s4}`), streams a §7 `InstallSnapshot` to `s4`, `s1` is killed, and `{s2,s3,s4}` keeps committing writes (`cluster_v2="joint-consensus-live"`).

That proves this isn't a toy spec — it is a real crash-surviving replicated KV store.

### Demo B: Interactive browser lab (Break Raft on purpose!)

Try the hosted version at **[midspiral.github.io/raft-lemmascript](https://midspiral.github.io/raft-lemmascript/)**, or start the web UI locally:

```sh
npm run dev
```

Open the local URL printed by Vite (or the hosted link above). It has **two tabs**:

1. **Tab 1 — Why Raft Needs Its Rules (The "Aha!" Moment):**
   - Select **1. Figure 8 Commit Bug** and click **Next Step →** (or **Auto-Play**) through all 8 steps with **`Verified Rule: ON (Safe)`**:
     - At **Step 5**, `S1` (now leader in Term 3) has replicated its old Term-1 entry `(t1: A)` onto `{S1, S2}` — a **majority** of the 3-node cluster!
     - At **Step 6**, `S1` tries to commit it — and **refuses**, because `log[idx - 1].term (1) !== currentTerm (3)`.
     - At **Step 7**, `S3` (which has `(t2: B)`) legally wins Term 4 from `{S3, S2}` and overwrites `(t1: A)`. Because `(t1: A)` was never committed, all four safety invariants stay **OK**!
   - Now toggle **`Verified Rule: OFF (Buggy Mutant)`** (you can jump directly to **Step 8** in the Step-by-Step Story list, or click **Reset** and **Auto-Play**):
     - At Step 6, `S1` **illegally commits `(t1: A)`** because it was on a majority.
     - At Steps 7 & 8, `S3` wins Term 4 and overwrites the committed `(t1: A)` with `(t2: B)` — **`Leader Complete` and `State Machine` immediately turn `BROKEN`** and `S3`'s slot #1 highlights **`CONFLICT!`**

2. **Tab 2 — Live KV Cluster (Real `RaftServer`):**
   - Click **Burst 6 Writes** → watch all 3 nodes commit, and once the log passes the configured snapshot threshold, compact older entries into a blue `SNAP 1..#N` badge.
   - Click **Kill Leader** (or **Crash** on a node card) → watch the remaining two elect a new leader, commit a new key, and then click **Restart** on the crashed node to watch it recover from its persisted WAL.
   - Click **Partition Leader**, then click **Write Here** on that isolated leader → watch the write time out because a minority cannot commit, while the connected majority elects a new leader. Click **Heal Partition** to watch the stale leader step down and converge.
   - Click **Swap → `{s2,s3,s4}`** or **Expand → 5 Nodes** → watch joining nodes start non-voting, catch up via `InstallSnapshot` / `AppendEntries`, and transition through §6 Joint Consensus.

That single toggle is the heart of Raft — and the heart of why we combine LemmaScript with Quint.

---

## 2. What is the point of combining LemmaScript + `lemmascript-quint` + Quint?

Look at how the layers of `raft-lemmascript` fit together:

```text
  src/raft.ts  (real TypeScript Raft rules + //@ contracts)
       │
       ├──▶ LemmaScript / Dafny (src/raft.dfy + proofs/raft_recovery.dfy)
       │      Proves: code ⇒ contract + recovery equivalence for ALL cluster sizes N >= 1, ALL log lengths L >= 0
       │
       └──▶ lemmascript-quint (src/raft.contracts.qnt)
              Compiles //@ contracts directly into Quint predicates & nondeterministic *_valid oracles
              │
              ▼
         specs/raft.qnt, raft_snapshot.qnt, raft_membership.qnt, raft_integrated.qnt
              Simulates: contract ⇒ global Raft safety, effect authorization & recovery equivalence across concurrent nodes, crashes, ambiguous persistence, snapshots & reconfig
              AND `mutate` drops one emitted contract clause at a time to test if every safety guard matters
              │
              ├──▶ quint-connect MBT (test/mbt.ts + test/mbt-node.ts + test/mbt-integrated.ts)
              │      Replays Quint traces against RaftCluster & real RaftNode (zero reconstructed RPCs in mbt-integrated.ts)
              │
              └──▶ Real runtime, conformance & negative-control tests (src/server.ts, FileStorage, HttpTransport, KVRefModel, NC-1a..NC-6)
                     Catches real async / disk / network / serialization / fault-injection bugs outside the pure math
```

Each layer catches a **completely different failure mode** that slips past the other three:

| If you accidentally... | Dafny (`verify:core`) | Quint + `mutate` | MBT (`test:mbt`) | Integration (`npm test`) |
|---|---|---|---|---|
| Write an off-by-one in `mergeLog` or snapshot indexing that only triggers at $N > 3$ | **Catches statically for all $N, L$** | Misses (finite small-cluster model) | Misses (finite small-cluster traces) | Might miss |
| **Forget the Figure 8 rule** (`log[idx-1].term === currentTerm`) in your spec & code | Passes (a weaker contract is *easier* to prove) | **Catches automatically in 15 states (`mutate`)** | Misses if spec also omits it | Usually misses without a hand-crafted Figure 8 test |
| **Drop one half of Joint Consensus** (`isJointQuorum`) | **Catches via `jointQuorum_intersects_both` lemma** *(would pass without that lemma)* | **Catches split-brain in 9–25 states (`mutate`)** | Misses if spec omits it | Usually misses |
| **Let `RaftNode` drift** from the Quint protocol (e.g. forget to clear `votedFor` or drop an entry kind) | Passes (`raft.ts` untouched) | Passes (`.qnt` untouched) | **Catches at exact diverging step** | Might miss |
| Introduce an **async bug in `RaftServer`** (e.g. a `propose()` queue deadlock or an old timeout canceling a reused-index waiter) | Passes (outside pure core) | Passes (outside abstract model) | Passes (sans-I/O `RaftNode` is sync) | **Catches immediately** |

**That is the whole point:**
- **LemmaScript** proves the specified contracts for *all* admissible inputs (any cluster size $N \ge 1$ and arbitrary log lengths).
- **`lemmascript-quint`** prevents the classic formal-verification blind spot — **writing a weak contract that Dafny proves with `0 errors`, but that isn't strong enough to keep the distributed system safe.**
- **`quint-connect` MBT + integration tests** keep the running TypeScript server locked to the verified design all the way down to real disk `fsync` and HTTP sockets.

For exact proof links, premises, and trust boundaries, see **[What is proved?](VERIFICATION.md)**.

---

## 3. Step-by-Step Walkthrough of Every Verification Command

Run each command in order from `raft-lemmascript/` to see every link in the chain yourself.

### Step 1: Verify the unbounded TypeScript core in Dafny

```sh
npm run verify:core
```

**Expected:**
```text
Generated: .../raft-lemmascript/src/raft.dfy.gen
Running dafny verify...

Dafny program verifier finished with 237 verified, 0 errors
```

Open [`src/raft.ts`](src/raft.ts) and look at three functions to see what Dafny just proved for *all* $N \ge 1, L \ge 0$:
- `findQuorumOverlap(a, b)` — constructively proves that **any two majorities over the same voter list of size $N \ge 1$ share a voter**.
- `mergeLog(log, prevLogIndex, entries)` — proves that a reordered `AppendEntries` RPC whose entries already match returns `log` untouched (never truncating a longer suffix!).
- `canCommitIndex(...)` — contains the 3-part Figure 8 commit guard:
  ```ts
  //@ ensures \result === (idx > currentCommit && log[idx - 1].term === currentTerm && isQuorum(countReplicatedAt(matchIndices, idx), clusterSize))
  ```

### Step 2: Emit Quint contracts straight from `src/raft.ts`

```sh
npm run quint:gen
```

Open the generated [`src/raft.contracts.qnt`](src/raft.contracts.qnt) and search for `computeCommitIndex_valid`. You'll see that `lemmascript-quint` compiled your `//@ ensures` annotations into a **nondeterministic oracle** `Set[int]` containing *every* return value your contract permits — without duplicating any Raft logic by hand in Quint.

### Step 3: Check all 4 multi-node Quint protocols & 29 non-vacuity observations

```sh
npm run quint:check
```

This checks:
1. **`specs/raft.qnt`** (§5 Core): 3 deterministic `quint test` scenarios (including `figure8SafetyTest` and `reorderedAppendNoTruncationTest`) + 1,000 traces on `raft_abstract` (Level 0) + 1,000 traces on `raft` (Level 1) + **7 enforced non-vacuity observations** confirming simulation actually reached leader elections, commits, conflict overwrites, stale-leader rejections, reordered non-truncating RPCs, and Figure 8 danger states.
2. **`specs/raft_snapshot.qnt`** (§7 Snapshots): 1 `quint test` + 600 traces + **3 observations** (including `snapshotRetainedSuffixObs` for §7 Step 6).
3. **`specs/raft_membership.qnt`** (§6 Joint Consensus): 2 `quint test` scenarios (`raft_membership` 3-node swap + `raft_expansion` 3→5 expansion) + 1,200 traces + **8 observations** (including mid-reconfiguration joint elections and newly joined servers winning leadership).
4. **`specs/raft_integrated.qnt`** (Integrated §5+§6+§7+§8 + `DurabilityGate` + Recovery): 4 `quint test` scenarios + 800 traces × 80 steps + **11 observations** covering pre-/post-rename persistence failures, crashes before `confirmPersist()`, Path 2A immediate heartbeats, compaction after apply, `InstallSnapshot` onto unconfigured joiners, empty-config compaction refusal, completed reconfiguration, §8 no-op commit recovery, `[NoOp, Command]` batch application, and durable client acks.

### Step 4: Watch `lemmascript-quint mutate` automatically rediscover all 3 famous Raft bugs

```sh
npm run test:mutate
```

*(You can also run one suite at a time: `node scripts/mutate.mjs core`, `node scripts/mutate.mjs snapshot`, or `node scripts/mutate.mjs membership`.)*

Without editing `src/raft.ts`, `lemmascript-quint` removes each `//@ ensures` clause and boolean conjunct one by one from the emitted Quint contracts in a temp sandbox, and asks Quint whether global Raft safety still holds (30 clauses tested: **19 killed, 7 survived, 2 emit-error, 2 typecheck-error, 0 runtime-error**). Watch for these exact lines in the output:

```text
[killed] canGrantVote[0.1]        drop votedFor check                   (3-state counterexample  — Election Safety!)
[killed] canGrantVote[0.2]        drop isLogUpToDate                    (14-state counterexample — Leader Completeness!)
[killed] canCommitIndex[0.1]      drop (log[idx - 1].term === currentTerm) (15-state counterexample — RAFT FIGURE 8!)
[killed] canCompactLog[0.2]       drop (compactTo <= lastApplied)       (7-state counterexample  — Unapplied Compaction!)
[killed] canCompactLog[0.3]       drop (compactTo === snapshotAppliedIndex) (22-state counterexample — Snapshot Boundary Mismatch!)
[killed] isJointQuorum[0.0]       drop isQuorum(oldVotes, oldSize)      (9-state counterexample  — §6 Split-Brain!)
[killed] isJointQuorum[0.1]       drop (!inJoint || isQuorum(newVotes)) (25-state counterexample — §6 Split-Brain!)
```

Notice what this proves: **some guards are already constrained by explicit Dafny lemmas (for example, removing the `C_new` quorum conjunct from both `isJointQuorum` and its postcondition fails `jointQuorum_intersects_both` in `src/raft.dfy`), while multi-node protocol guards not tied to a separate local Dafny theorem—such as Figure 8's `log[idx - 1].term === currentTerm` in `canCommitIndex`, `canGrantVote`, `canCompactLog`, or `canAcceptSnapshot`—would still verify with `0 errors` in Dafny if omitted from both implementation and contract, and `lemmascript-quint mutate` catches those protocol omissions automatically with concrete multi-node counterexamples.**

### Step 5: Replay Quint traces against the TypeScript implementations

```sh
npm run test:mbt
```

This runs three `quint-connect` MBT harnesses:
- `test/mbt.ts`: replays 60 traces (2,160 steps) against `RaftCluster` + all 4 RPC sets.
- `test/mbt-node.ts`: replays 120 traces (5,497 steps) directly against **3 independent production `RaftNode` + `MemoryStorage` instances**.
- `test/mbt-integrated.ts`: replays 150 traces (9,016 steps, plus a deterministic overwritten-proposal check) from `specs/raft_integrated.qnt` against **4 real `RaftNode` + `FaultDisk` + non-idempotent `HistoryStateMachine` instances** (both with and without `reset()`) with **zero reconstructed RPCs** across all 6 RPC bags, `disk`/`durable`, `appliedHistory`, and `ackedClientWrites` — 0 state mismatches across all 16,673 steps.

### Step 6: Run unit, real disk/HTTP integration, conformance & negative-control tests

```sh
npm test
```

Runs 65 tests (57 unit, integration & `KVRefModel` conformance tests + **8 consolidated mandatory negative controls NC-1a..NC-6** in `test/negative-controls.test.ts`, also runnable directly via `npm run test:nc`), covering:
- Constructive quorum intersection up to $N = 51$ nodes and 7-node / 250-entry commit calculations.
- `RaftNode` edge cases: Figure 2 Step 5 commit capping, stale `AppendEntriesResp` `nextIndex` bounds + snapshot repair, non-voting joining startup, removed-leader commit broadcast, and 1-node shrink.
- Full 3-node → 4-node `FileStorage` (disk `fsync`) lifecycle: leader crash + disk reload, network partition + stale-leader heal, automatic §7 snapshotting + `InstallSnapshot`, and live §6 joint-consensus reconfiguration.
- Persistence durability & recovery: persist-before-send ordering, follower/leader persistence failure injection (fail-closed + retransmission + recovery), full-cluster restart recovery via §8 no-op with zero new writes, and 3→5 expansion under partition.
- Real `HttpTransport` (`node:http` TCP sockets) 3-node KV cluster.

---

## 4. Map of the Repository

| File | Role |
|---|---|
| [`src/raft.ts`](src/raft.ts) + [`src/raft.dfy`](src/raft.dfy) + [`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy) | Unbounded §5/§6/§7 Raft math + semantic `EntryPayload` + recovery equivalence + `DurabilityGate` (237 Dafny VCs) |
| [`src/codec.ts`](src/codec.ts) | Strict versioned WAL v3 & RPC v2 boundary codecs |
| [`src/raft.contracts.qnt`](src/raft.contracts.qnt) | Auto-generated Quint contracts & `*_valid` oracles |
| [`specs/raft.qnt`](specs/raft.qnt), [`raft_snapshot.qnt`](specs/raft_snapshot.qnt), [`raft_membership.qnt`](specs/raft_membership.qnt), [`raft_integrated.qnt`](specs/raft_integrated.qnt) | Multi-node Quint protocols (§5, §7, §6, and integrated `DurabilityGate` + recovery) |
| [`test/mbt-integrated.ts`](test/mbt-integrated.ts) + [`test/negative-controls.test.ts`](test/negative-controls.test.ts) | Zero-reconstruction integrated MBT (150 traces / 9,016 steps) & 8 mandatory negative controls (NC-1a..NC-6) |
| [`src/node.ts`](src/node.ts) | Production sans-I/O `RaftNode` state machine |
| [`src/storage.ts`](src/storage.ts) / [`src/transport.ts`](src/transport.ts) | Crash-safe `FileStorage` (`fsync`+rename) & `HttpTransport` (`node:http`) |
| [`src/server.ts`](src/server.ts) + [`src/kv.ts`](src/kv.ts) + [`src/kv-cli.ts`](src/kv-cli.ts) | Async `RaftServer`, replicated `KVStateMachine`, multi-process CLI |
| [`src/LiveClusterDemo.tsx`](src/LiveClusterDemo.tsx) + [`src/App.tsx`](src/App.tsx) | Browser live KV cluster + Figure 8 mutant visualizer |
| [`scripts/demo-cluster.mjs`](scripts/demo-cluster.mjs) | 1-command 4-process OS `SIGKILL` + WAL + §7 + §6 demo |
| [`VERIFICATION.md`](VERIFICATION.md), [`DESIGN.md`](DESIGN.md) & [`RETROSPECTIVE.md`](RETROSPECTIVE.md) | Proof claims & premises, full architecture, and honest retrospective |

Run the entire build + verification + MBT + mutation pipeline in one command:

```sh
npm run verify:all
```
