# `raft-lemmascript` — Raft Consensus Reference Implementation in TypeScript

A runnable TypeScript Raft consensus library and replicated KV store built on [**LemmaScript**](https://github.com/midspiral/LemmaScript) + [**`lemmascript-quint`**](https://github.com/midspiral/lemmascript-quint) + [**Quint**](https://quint-lang.org/), combining **deductively verified pure helper functions**, **simulated Quint protocol models**, and an **empirically tested async runtime**.

Implements the core four capability areas tracked on [`raft.github.io/#implementations`](https://raft.github.io/#implementations) (see [LIMITATIONS.md](LIMITATIONS.md) for intentionally omitted features such as `ReadIndex`, client deduplication, Pre-Vote, and chunked snapshots):

| Capability | Scope | Implementation & Evidence |
|---|---|---|
| **Leader Election & Log Replication (§5, §8)** | Core implemented | Sans-I/O [`RaftNode`](src/node.ts) (`nextIndex[]` conflict backtracking, randomized timeouts, heartbeats, election no-op, `lastApplied`, Figure 8 commit rule) calling Dafny-verified helpers in [`src/raft.ts`](src/raft.ts); empirically locked to `specs/raft.qnt` & `specs/raft_integrated.qnt` via `quint-connect` MBT |
| **Persistence (Crash-Safe Storage)** | Full-file JSON WAL | Pluggable [`RaftStorage`](src/storage.ts) + atomic [`FileStorage`](src/storage.ts) (`tmp` + `fsync` + `rename` + dir `fsync`); [`RaftNode`](src/node.ts) + [`RaftServer`](src/server.ts) enforce the three-stage `DurabilityGate` (**persist-before-send** and **fail-closed** on save/apply errors), verified by Dafny Theorems 7–8, `specs/raft_integrated.qnt`, zero-reconstruction MBT, and failure-injection tests |
| **Log Compaction / Snapshots (§7)** | Single-RPC snapshots | Dafny-verified offset-translated log helpers (`compactLogSuffix`, `canCompactLog`, `canAcceptSnapshot`, `installSnapshotSuffix` Step 6 retention) + unbounded recovery-equivalence proofs (`proofs/raft_recovery.dfy`) + [`InstallSnapshot`](src/node.ts) + `specs/raft_snapshot.qnt` + `specs/raft_integrated.qnt` + integrated MBT & conformance tests |
| **Dynamic Membership Changes (§6)** | Joint Consensus | Dafny-verified dual-quorum helpers (`isJointQuorum`, `canStartConfigChange`, `computeJointCommitIndex`) + non-voting joining-node startup (`join: true`) + `specs/raft_membership.qnt` (`raft_membership` + `raft_expansion`) + `specs/raft_integrated.qnt` + integrated MBT & integration tests |
| **Real Networking & Replicated KV** | Plaintext HTTP / KV | Zero-dependency [`HttpTransport`](src/transport.ts) (`node:http`), [`KVStateMachine`](src/kv.ts) (`set`/`del`/`cas`), and runnable multi-process CLI ([`src/kv-cli.ts`](src/kv-cli.ts)) (integration-tested only) |

New to Raft or wondering what the point of combining LemmaScript, `lemmascript-quint`, and Quint is? Start with **[TUTORIAL.md](TUTORIAL.md)** (15-minute hands-on walkthrough, zero Raft background assumed). Also see:
- **[LIMITATIONS.md](LIMITATIONS.md)** — upfront list of omitted features (§6.3 client dedup, §6.4 `ReadIndex`, Pre-Vote, chunked snapshots), storage/HTTP trade-offs, and exact verification boundaries (what is proved vs. simulated vs. only tested).
- **[DESIGN.md](DESIGN.md)** — four-layer architecture, contract mutation table, and trust boundary.
- **[RETROSPECTIVE.md](RETROSPECTIVE.md)** — honest account of what each layer actually caught (and missed) while building this repo.

## Two Live Demos

### 1. Interactive Browser Demo ([try live web demo](https://midspiral.github.io/raft-lemmascript/))

Try it directly in your browser at **[midspiral.github.io/raft-lemmascript](https://midspiral.github.io/raft-lemmascript/)**, or run it locally:

```sh
npm install
npm run dev
```

Open the local URL printed by Vite (or the live link above) for two tabs:
- **Why Raft Needs Its Rules:** Step through **Raft Figure 8 (§5.4.2)** with a live **`Verified Rule: ON / OFF`** toggle to watch `Leader Completeness` and `State Machine Safety` break when the guard is removed, plus **Reordered Packet (§5.3)** and **Stale Leader Fencing**.
- **Live KV Cluster:** Runs real async [`RaftServer`](src/server.ts) + [`RaftNode`](src/node.ts) + [`KVStateMachine`](src/kv.ts) nodes directly in the browser with real election timers, `PUT`/`DEL`/burst writes, **Kill / Restart**, **Partition / Heal**, automatic **§7 Snapshot Compaction + `InstallSnapshot`**, and 1-click **§6 Joint-Consensus Reconfiguration** (`{s2,s3,s4}` or 5-node expansion).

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

## Verification Summary (What Is Proved vs. Simulated vs. Tested)

1. **Deductively Proved Pure Helpers, Recovery Equivalence & `DurabilityGate` ([`src/raft.ts`](src/raft.ts) + [`src/raft.dfy`](src/raft.dfy) + [`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy) — `243 verified, 0 errors`, zero axioms):**
   - Semantic log entries (`EntryPayload`: `"command" | "config" | "noop"`), structural equality (`logEntryEquals` / `logsAgreeUpTo`), unique non-empty member validation (`hasValidMembers`, `isValidVotingConfig`), and $O(\log n)$-stack prefix config lookup (`lastConfigOffsetInPrefix`, `hasValidConfigAfterPrefix`).
   - Constructive unbounded quorum intersection (`findQuorumOverlap`) and joint-quorum intersection (`jointQuorum_intersects_both`) for all $N \ge 1$.
   - Safe `AppendEntries` reconciliation (`mergeLog` + `mergeLog_preserves_committed` + `mergeLog_preserves_semantic_entries`) for all $L \ge 0$.
   - Snapshot offset indexing, compaction bounds (including `compactTo <= lastApplied`, `compactTo === snapshotAppliedIndex`, and post-prefix config validity), Step 6 suffix retention, `nextIndex` backtracking, and Figure 8 + Joint-Consensus commit guards.
   - **Three-Stage `DurabilityGate` & Effect Authorization (`src/raft.ts` + Theorems 7–8 in [`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy)):** `GatePhase` (`ready | awaiting_persist | halted`), `ApplyStatus` (`synced | restore_pending`), `DurableState`, structural `durableEquals` ($O(\log n)$-stack), Path 2A immediate vs. Path 2B persisted release, post-persistence RPC authorization (`canSendVoteResponse`, exact-agreement `canSendAppendResponse`, two-branch `canSendInstallSnapshotResponse`), Stage 3 sequential `canRestoreSnapshot`/`canApplyNextEntry`/`canCompleteClientProposal`/`canCompactUnderGate`, `canExposeLocalRead` dirty-read blocking after `failApply()`, and ambiguous post-rename disk recovery safety (`preDurable` vs. `nextDurable`).
   - **Unbounded Recovery Equivalence ([`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy)):** index-preserving `ExtractIndexedCommands` homomorphism, `EffectiveConfig`/`FoldConfig` equivalence, and unbounded compaction, restart, step-by-step replay, and `InstallSnapshot` recovery-equivalence theorems (separating installed committed prefixes from retained uncommitted local tails) parameterized over any `StateMachineSpec<S>` satisfying the Codec Round-Trip and Reset laws.
2. **Randomized Simulation of Bounded Quint Protocol Models ([`specs/raft.qnt`](specs/raft.qnt), [`specs/raft_snapshot.qnt`](specs/raft_snapshot.qnt), [`specs/raft_membership.qnt`](specs/raft_membership.qnt), [`specs/raft_integrated.qnt`](specs/raft_integrated.qnt)):**
   - 10/10 `quint test` scenarios, **4,600 simulated traces** across **6 protocol modules** (`raft_abstract`, `raft`, `raft_snapshot`, `raft_membership`, `raft_expansion`, and `raft_integrated`), 0 safety violations, **29/29 non-vacuity observations** enforced (including all 11 integrated observations covering pre-/post-rename persistence failures, `crashBeforeConfirm`, Path 2A immediate heartbeats, compaction after apply, `InstallSnapshot` onto unconfigured joiners, empty-config compaction refusal, full `C_old -> C_new` reconfiguration, §8 no-op prior-term commit recovery, `[NoOp, Command]` batch application, and durable client acks; safety only, not exhaustive model checking).
3. **Quint Contract Mutation Suite (`npm run test:mutate` — 30 clauses tested: 19 killed, 7 survived, 2 emit-error, 2 typecheck-error, 0 runtime-error):**
   - Mutates emitted Quint contract oracles (`*_valid`) and automatically rediscovers **Raft Figure 8 (§5.4.2)** (`canCommitIndex[0.1]` & `canCommitJointIndex[0.1]`), **§6 Disjoint-Majorities Split Brain** (`isJointQuorum[0.0]` & `[0.1]`), and **§7 Unapplied Compaction, Snapshot-Boundary Mismatch & Stale Snapshots** (`canCompactLog[0.0]`, `[0.2]`, `[0.3]`, `canAcceptSnapshot[0.0]` & `[0.2]`).
4. **Empirically Tested Runtime (Three-Tier `quint-connect` MBT + Unit, Integration, Conformance & Negative-Control Suite):**
   - `test/mbt.ts`: 60 traces / **2,160 steps** against `RaftCluster` (`specs/raft.qnt`).
   - `test/mbt-node.ts`: 120 traces / **5,497 steps** against 3 real sans-I/O `RaftNode` + `MemoryStorage` instances (`specs/raft.qnt`).
   - **`test/mbt-integrated.ts` (zero-reconstruction integrated MBT):** 150 traces / **9,016 steps** (+ deterministic 23-step overwritten-proposal replay) against 4 real `RaftNode`s (`s1..s3` original voters + `s4` non-voting joiner) + `FaultDisk` (pre- and post-rename persistence faults) + non-idempotent `HistoryStateMachine`s (both with and without `reset()`), checking **all 6 RPC bags** verbatim from emitted `RaftNode` messages (0 reconstructed RPCs), `durable` vs. `disk`, `gatePhase`, `applyStatus`, `config`, `nextIndex`/`matchIndex`, `appliedHistory`, and `ackedClientWrites` across **19/19 required actions** (**16,673 total verified MBT steps** across all 3 harnesses, 0 diffs).
   - `test/raft.test.ts`, `test/integration.test.ts`, `test/state-machine-conformance.test.ts` & [`test/negative-controls.test.ts`](test/negative-controls.test.ts): **61 tests** (53 unit, integration & independent `KVRefModel` conformance tests plus **8 consolidated mandatory negative controls NC-1a, NC-1b, NC-2, NC-3, NC-4, NC-5a, NC-5b, NC-6** proving injected historical bugs fail loudly across boundary codecs, zero-reconstruction integrated MBT, `KVRefModel`, `DurabilityGate`, verified compaction guards, and the mutation CI gate).

## Commands

```sh
npm run dev                 # Interactive Raft & Figure 8 visualizer (Vite)
npm run build               # Typecheck + production bundle
npm run verify:core         # Dafny verification of src/raft.ts + proofs/raft_recovery.dfy (243 VCs, 0 errors)
npm run quint:check         # lemmascript-quint check + all 6 Quint modules (§5, §7, §6, integrated) + 29 observations
npm test                    # 61 tests (53 unit/integration/KVRefModel conformance + 8 consolidated negative controls)
npm run test:nc             # 8 consolidated mandatory negative controls (NC-1a..NC-6)
npm run test:mbt            # Three-tier quint-connect MBT (RaftCluster + RaftNode + integrated zero-reconstruction, 16,673 steps)
npm run test:mbt:integrated # Zero-reconstruction integrated MBT only (150 traces / 9,016 steps)
npm run test:mutate         # Full 3-spec Quint contract mutation suite (30 clauses: 19 killed, 7 survived, 4 emit/typecheck)
npm run verify:all          # Everything end-to-end
```
