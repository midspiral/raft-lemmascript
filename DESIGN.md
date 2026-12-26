# `raft-lemmascript` — Design & Verification Methodology

`raft-lemmascript` is a runnable TypeScript Raft reference implementation (Sections 5, 6, 7, plus §8 election no-op of Ongaro & Ousterhout) built on **LemmaScript**, **`lemmascript-quint`**, and **Quint**:
- **LemmaScript (Dafny)** deductively proves the pure consensus, snapshot-offset, and joint-quorum helper functions in `src/raft.ts` for **all** cluster sizes $N \ge 1$ and **all** log lengths $L \ge 0$.
- **`lemmascript-quint`** exports those contracts as nondeterministic Quint oracles (`*_valid`) and tests each emitted contract clause against bounded multi-node Quint protocol simulations.
- **Sans-I/O [`RaftNode`](src/node.ts) + [`RaftServer`](src/server.ts) + [`FileStorage`](src/storage.ts) + [`HttpTransport`](src/transport.ts)** provide the runnable multi-process Raft runtime, empirically tested via `quint-connect` MBT (§5) and unit/integration tests (including persistence failure injection, full-cluster restart, §7 snapshots, and §6 membership expansion/reconfiguration).

---

## Four-Layer Architecture

### 1. Unbounded Verified Core, Recovery Equivalence & `DurabilityGate` ([`src/raft.ts`](src/raft.ts) + [`src/raft.dfy`](src/raft.dfy) + [`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy) → 237 VCs, 0 errors)
Verified in Dafny with zero axioms (registered via [`lemmascript.json`](lemmascript.json)):
- **Semantic Log Entries & Config Validation:** `EntryPayload` (`"command" | "config" | "noop"`), `LogEntry = { term, payload }`, structural equality (`entryPayloadEquals`, `logEntryEquals`, `logsAgreeUpTo`), unique non-empty member validation (`hasValidMembers`, `isValidVotingConfig`, `isValidConfigPayload`), and $O(\log n)$-stack rightmost prefix config lookup (`lastConfigOffsetInRange`, `lastConfigOffsetInPrefix`, `hasValidConfigAfterPrefix`).
- **Three-Stage `DurabilityGate` & Effect Authorization:** `GatePhase` (`ready | awaiting_persist | halted`), `ApplyStatus` (`synced | restore_pending`), `DurableState`, `durableEquals`, Path 2A vs. Path 2B branching (`nextGatePhaseOnPropose`), post-persistence RPC authorization (`canSendVoteResponse`, exact-agreement `canSendAppendResponse`, two-branch `canSendInstallSnapshotResponse`), Stage 3 guards (`canRestoreSnapshot`, `canApplyNextEntry`, `canCompleteClientProposal`, `canCompactUnderGate`, `canExposeLocalRead`), plus **Theorems 7–8** (`durabilityGate_effect_soundness`, `appendResponse_requires_exact_durable_agreement`, `ambiguous_persist_recovery_safety`) in `proofs/raft_recovery.dfy`.
- **Unbounded Recovery Equivalence ([`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy)):** Proves semantic `mergeLog` preservation, index-preserving `ExtractIndexedCommands` concatenation, `EffectiveConfig`/`FoldConfig` equivalence, and compaction, restart, sequential replay, and `InstallSnapshot` recovery equivalence (including explicit boundary-term and uncommitted retained-tail semantics) over any abstract `StateMachineSpec<S>`.
- **§5 Election & Quorum Math:** `isQuorum`, `countVotes`, `countBothVotes`, constructive unbounded **Quorum Intersection** (`findQuorumOverlap`), `isLogUpToDate`, `canGrantVote`.
- **§5 Log Matching & Reconciliation:** `prevLogMatches`, `canAcceptAppend`, `findFirstConflict`, `mergeLog` + `mergeLog_preserves_committed` (never truncates a longer matching suffix on reordered RPCs; never overwrites committed prefixes).
- **§5.4.2 Figure 8 Commit Rule:** `countReplicatedAt`, `canCommitIndex`, `computeCommitIndex`, `advanceFollowerCommit`, plus safe `nextIndexOnReject` backtracking.
- **§7 Log Compaction & Snapshots:** offset-translated `snapLastLogIndex`, `snapLastLogTerm`, `snapTermAt`, `snapPrevLogMatches`, `canCompactLog`, `compactLogSuffix`, `canAcceptSnapshot`, and `installSnapshotSuffix` (Step 6 suffix retention when existing log matches `(lastIncludedIndex, lastIncludedTerm)`).
- **§6 Joint-Consensus Membership Changes:** `isJointQuorum`, unbounded **Joint-Quorum Intersection** (`jointQuorum_intersects_both` proving any $C_{\text{old,new}}$ quorum intersects every $C_{\text{old}}$ quorum and every $C_{\text{new}}$ quorum), `canStartConfigChange`, `canCommitJointIndex`, `computeJointCommitIndex`.

### 2. Generated Quint Contract Seam ([`src/raft.contracts.qnt`](src/raft.contracts.qnt))
Generated strictly by `lemmascript-quint check src/raft.ts` with zero hand-duplicated Raft math.

### 3. Multi-Node Quint Protocol Specifications
All four specs import `src/raft.contracts.qnt` directly:

1. **Core Raft §5 ([`specs/raft.qnt`](specs/raft.qnt)):**
   - **Level 0 (`raft_abstract`):** Quorum-step Raft (`1,000 traces × 25 steps`, 0 violations, `figure8GuardedObs` observed).
   - **Level 1 (`raft`):** Full 9-action async RPC Raft (`3/3` `quint test` scenarios, `1,000 traces × 45 steps`, 0 violations, **6/6 enforced observations**: `electedLeaderObs`, `committedEntryObs`, `conflictOverwriteObs`, `staleLeaderRejectedObs`, `reorderedAppendObs`, `figure8GuardedObs`).
2. **Snapshots & Compaction §7 ([`specs/raft_snapshot.qnt`](specs/raft_snapshot.qnt)):**
   - Local compaction racing with elections, suffix replication, and `InstallSnapshot` (`1/1` `quint test`, `600 traces × 30 steps`, 0 violations, **3/3 enforced observations**: `compactedObs`, `installedSnapshotObs`, `snapshotRetainedSuffixObs`).
3. **Joint-Consensus Membership §6 ([`specs/raft_membership.qnt`](specs/raft_membership.qnt)):**
   - **`raft_membership` (3-node swap):** $\{s_1, s_2, s_3\} \to (\{s_1, s_2, s_3\}, \{s_3, s_4, s_5\}) \to \{s_3, s_4, s_5\}$ with joining nodes initialized non-voting (`EMPTY_CFG`) and active membership derived directly from replicated `Config` log payloads (`1/1` `quint test`, `600 traces × 30 steps`, 0 violations, **4/4 enforced observations**: `jointEnteredObs`, `jointElectionObs`, `newConfigCommittedObs`, `newClusterLeaderObs`).
   - **`raft_expansion` (3→5 expansion):** $\{s_1, s_2, s_3\} \to (\{s_1, s_2, s_3\}, \{s_1, s_2, s_3, s_4, s_5\}) \to \{s_1, s_2, s_3, s_4, s_5\}$ with joining nodes initialized non-voting (`EMPTY_CFG`), payload-derived `C_old,new -> C_new` membership, mid-expansion joint elections, and disjoint-majority safety (`1/1` `quint test`, `600 traces × 30 steps`, 0 violations, **4/4 enforced observations**: `jointEnteredObs`, `jointElectionObs`, `newConfigCommittedObs`, `expandedLeaderObs`).
4. **Integrated Protocol, DurabilityGate & Recovery Model ([`specs/raft_integrated.qnt`](specs/raft_integrated.qnt)):**
   - 4 nodes (`C_old = {s1, s2, s3}` + non-voting joiner `s4`), distinct physical `disk` vs. confirmed `durable`, three-stage `DurabilityGate` (`persistOk`, pre-/post-rename `persistFail(diskWroteNew)`, `crashBeforeConfirm(diskWroteNew)`, `crashAndRecover`, Path 2A immediate heartbeats), `nextIndex`-driven replication, compaction at `lastApplied`, `InstallSnapshot`, §6 joint-consensus reconfiguration (`{s1,s2,s3} -> {s2,s3,s4}`), §8 election no-op recovery, step-by-step `applyNext` into index-preserving `appliedHistory`, `failApply`, and `ackedClientWrites` (`4/4` `quint test` scenarios, `800 traces × 80 steps`, 0 violations of `CoreRaftSafetyInv && EffectAuthorizationInv && RecoveryEquivalenceInv && ClientAckDurabilityInv`, **11/11 enforced observations**).

### 4. Production Runtime Library, Three-Tier MBT, Conformance & Negative-Control Suite
- **Sans-I/O [`RaftNode`](src/node.ts):** Enforces the three-stage `DurabilityGate` structurally (`gatePhase`, `applyStatus`, `confirmPersist()`, `failPersist()`, `pendingSnapshotRestore()`, `confirmSnapshotRestored()`, `nextEntryToApply()`, `confirmApplied()`, `failApply()`, `canReadLocalState()`, `replicateTo()`). Supports non-voting joining startup (`join: true` / `initialMembers: []`) and Raft §8 current-term leader no-ops on election.
- **Crash-Safe [`FileStorage`](src/storage.ts):** Persists `currentTerm`, `votedFor`, `snapshotIndex`, `snapshotTerm`, `snapshotData`, `snapshotConfig`, and `log` via temp file + `fsync` + atomic `rename` + directory `fsync`.
- **Network [`HttpTransport`](src/transport.ts) & [`InMemoryTransport`](src/transport.ts):** Zero-dependency `node:http` RPC server/client over TCP plus programmable partitionable in-memory transport.
- **[`RaftServer`](src/server.ts) + [`KVStateMachine`](src/kv.ts) + [`src/kv-cli.ts`](src/kv-cli.ts):** Thin Stage 1 → Stage 2 → Stage 3 I/O driver that serializes transitions, enforces **persist-before-send**, latches fail-closed halts on persistence or state-machine errors (blocking dirty local reads via `readState()` / HTTP 503), dispatches outbound RPCs concurrently, auto-compacts logs at configurable thresholds, and serves a real multi-process HTTP KV store.
- **Three-Tier `quint-connect` MBT (`16,673` total verified steps, 0 diffs):**
  - [`test/mbt.ts`](test/mbt.ts): 60 traces / **2,160 steps** locking `RaftCluster` + RPC sets to `specs/raft.qnt`.
  - [`test/mbt-node.ts`](test/mbt-node.ts): 120 traces / **5,497 steps** locking 3 independent `RaftNode` + `MemoryStorage` instances to `specs/raft.qnt`.
  - [`test/mbt-integrated.ts`](test/mbt-integrated.ts): 150 traces / **9,016 steps** (+ deterministic overwritten-proposal replay) locking 4 real `RaftNode` + `FaultDisk` + non-idempotent `HistoryStateMachine` (both with and without `reset()`) instances to `specs/raft_integrated.qnt` with **zero reconstructed RPCs** (all 6 RPC bags pulled verbatim from real `RaftNode` emissions, exact `disk`/`durable`/`appliedHistory`/`ackedClientWrites` comparison, 19/19 required actions covered).
- **Unit, Integration, Conformance & Negative-Control Suite ([`test/raft.test.ts`](test/raft.test.ts), [`test/integration.test.ts`](test/integration.test.ts), [`test/state-machine-conformance.test.ts`](test/state-machine-conformance.test.ts), [`test/negative-controls.test.ts`](test/negative-controls.test.ts)):** 65 tests (57 unit, integration & independent `KVRefModel` conformance tests + **8 consolidated mandatory negative controls NC-1a, NC-1b, NC-2, NC-3, NC-4, NC-5a, NC-5b, NC-6** verifying injected faults fail loudly across boundary codecs, zero-reconstruction integrated MBT, `KVRefModel`, `DurabilityGate`, verified compaction guards, and the mutation CI gate).
- **Trusted Caller & Runtime Discipline:** See [LIMITATIONS.md](LIMITATIONS.md) for explicit boundary assumptions (reference ownership of exposed `RaftNode` fields, pure non-reentrant `rng`, synchronous `StateMachine` methods, and guarded local-read discipline via `RaftServer.readState()` / `canReadLocalState`).

---

## Automated Contract Mutation Findings (`npm run test:mutate`)

Without modifying `src/raft.ts`, `lemmascript-quint mutate` drops each safety clause/conjunct in the emitted Quint contracts (`*_valid`) and checks whether Raft's global safety invariants catch the weakened contract (**30 clauses tested: 19 killed, 7 survived, 2 emit-error, 2 typecheck-error, 0 runtime-error** across all 3 specs; the 2 `emit-error` clauses are `findFirstConflict[0..1]` and the 2 `typecheck-error` clauses are `computeCommitIndex[0..1]`, where dropping return-range bounds removes the finite enumeration domain for `*_valid`):

### Core Raft §5 (`specs/raft.qnt` / `raft_abstract`)
| Clause | Dropped Condition | Outcome | Bug Rediscovered |
|---|---|---|---|
| `canGrantVote[0.0]` | `reqTerm >= currentTerm` | **Killed** (12 states) | Stale-term vote grant |
| `canGrantVote[0.1]` | `votedFor` single-vote check | **Killed** (3 states) | Double-voting violates `ElectionSafetyInv` |
| `canGrantVote[0.2]` | `isLogUpToDate(...)` | **Killed** (14 states) | Stale candidate violates `LeaderCompletenessInv` |
| `canAcceptAppend[0.0]` | `reqTerm >= currentTerm` | **Killed** (8 states) | Stale leader overwrites follower |
| `canAcceptAppend[0.1]` | `prevLogMatches(...)` | **Killed** (20 states) | Inconsistent prefix violates `LogMatchingInv` |
| `findFirstConflict[2]`, `[3]` | Match soundness & divergence | **Killed** (6, 8 states) | Corrupt `mergeLog` reconciliation |
| **`canCommitIndex[0.1]`** | **`log[idx - 1].term === currentTerm`** | **Killed** (15 states) | **Raft Figure 8 (§5.4.2)** — old-term majority entry committed & overwritten |
| `canCommitIndex[0.2]` | `isQuorum(...)` | **Killed** (7 states) | Minority commit lost on leader change |
| `computeCommitIndex[2]` | Soundness (`canCommitIndex`) | **Killed** (7 states) | Unqualified index committed |

### Log Compaction & Snapshots §7 (`specs/raft_snapshot.qnt`)
| Clause | Dropped Condition | Outcome | Bug Rediscovered |
|---|---|---|---|
| `canCompactLog[0.0]` | `compactTo > snapshotIndex` | **Killed** (25 states) | Snapshot index regression |
| **`canCompactLog[0.2]`** | **`compactTo <= lastApplied`** | **Killed** (7 states) | **Compacting unapplied / uncommitted entries (§7)** |
| **`canCompactLog[0.3]`** | **`compactTo === snapshotAppliedIndex`** | **Killed** (22 states) | **Snapshot-to-index mismatch (replaying already-snapshotted suffix)** |
| `canCompactLog[0.1]` | `compactTo <= commitIndex` | Survived | Logically implied by `lastApplied <= commitIndex` + `[0.2]` |
| `canCompactLog[0.4]` | `hasValidConfigAfterPrefix(...)` | Survived | Guards non-voting joiner snapshots (covered by NC-5a & `joinerRefusesEmptyCompactObs` in `raft_integrated.qnt`) |
| `canAcceptSnapshot[0.0]` | `reqTerm >= currentTerm` | **Killed** (20 states) | Stale leader installs old snapshot |
| `canAcceptSnapshot[0.2]` | `lastIncludedIndex > commitIndex` | **Killed** (26 states) | Snapshot overwrites committed state |
| `canAcceptSnapshot[0.1]` | `lastIncludedIndex > snapshotIndex` | Survived | Logically implied by `commitIndex >= snapshotIndex` + `[0.2]` |
| `canAcceptSnapshot[0.3]` | `isValidVotingConfig(reqConfig)` | Survived | Defensive guard against invalid peer config (covered by NC-5a) |

### Joint-Consensus Membership §6 (`specs/raft_membership.qnt`)
| Clause | Dropped Condition | Outcome | Bug Rediscovered |
|---|---|---|---|
| **`isJointQuorum[0.0]`** | **`isQuorum(oldVotes, oldSize)`** | **Killed** (9 states) | **§6 Disjoint-majorities split brain** ($C_{\text{old}}$ vs $C_{\text{old,new}}$) |
| **`isJointQuorum[0.1]`** | **`!inJoint \|\| isQuorum(newVotes, newSize)`** | **Killed** (25 states) | **§6 Disjoint-majorities split brain** ($C_{\text{old,new}}$ vs $C_{\text{new}}$) |
| **`canCommitJointIndex[0.1]`** | **`log[idx - 1].term === currentTerm`** | **Killed** (24 states) | **Raft Figure 8 under joint consensus** |
| `canCommitJointIndex[0.2]` | `isJointQuorum(...)` | **Killed** (19 states) | Non-quorum commit during reconfiguration |

---

## Explicit Trust Boundary

What remains outside the formal proof:
- **Liveness & linearizable reads:** All Quint checks verify safety, effect-authorization, and recovery-equivalence invariants (plus 29 enforced non-vacuity observations); leader election liveness under partial synchrony and ReadIndex/lease-read optimizations are outside this safety proof.
- **Bounded protocol models & empirical MBT:** Pure helper functions, recovery equivalence, and `DurabilityGate` in `src/raft.ts` + `proofs/raft_recovery.dfy` are deductively proved for all $N \ge 1, L \ge 0$; Quint simulates finite cluster instances (3 nodes for §5/§7, 4 nodes for integrated, 5 nodes for §6 swap and 3→5 expansion); `RaftCluster` and `RaftNode` are empirically locked to `specs/raft.qnt` and `specs/raft_integrated.qnt` across 330 combined traces / 16,673 steps.
- **OS, filesystem, and UI layers:** Node.js `fs.fsync` / kernel disk durability semantics, TCP/HTTP transport framing, `JSON.parse`/`JSON.stringify` serialization, and React DOM rendering (`src/App.tsx`) sit outside the formal proof boundary.
