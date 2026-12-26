# `raft-lemmascript` — Design & Verification Methodology

[What is proved?](VERIFICATION.md) gives the guarantees, their assumptions and the evidence for each. This document describes how the pieces fit together and which contract changes the protocol models detect.

## Four-Layer Architecture

### 1. Verified Pure Core & Companion Proofs ([`src/raft.ts`](src/raft.ts), [`src/raft.dfy`](src/raft.dfy), [`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy))
Verified in Dafny with zero axioms (registered via [`lemmascript.json`](lemmascript.json)). See [What is proved?](VERIFICATION.md) for theorem statements, links, and premises.
- **Semantic Log Entries & Config Validation:** `EntryPayload` (`"command" | "config" | "noop"`), structural equality (`logEntryEquals`, `logsAgreeUpTo`), unique non-empty member checks (`hasValidMembers`, `isValidVotingConfig`), and $O(\log n)$-stack rightmost prefix config lookup (`lastConfigOffsetInPrefix`, `hasValidConfigAfterPrefix`).
- **Three-Stage `DurabilityGate` & Effect Authorization:** `GatePhase` (`ready | awaiting_persist | halted`), `ApplyStatus` (`synced | restore_pending`), structural `durableEquals`, Path 2A immediate vs. Path 2B persisted release, post-persistence RPC guards (`canSendVoteResponse`, exact-agreement `canSendAppendResponse`, two-branch `canSendInstallSnapshotResponse`), Stage 3 apply/restore/compact/client-completion/local-read guards, and ambiguous post-rename recovery proofs.
- **Unbounded Recovery Equivalence ([`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy)):** `mergeLog` semantic preservation, index-preserving command extraction, config-fold equivalence, and compaction, restart, sequential replay, and `InstallSnapshot` recovery equivalence parameterized over any abstract `StateMachineSpec<S>`.
- **Core Consensus Math (§5, §6, §7):** Constructive unbounded quorum and joint-quorum intersection (`findQuorumOverlap`, `jointQuorum_intersects_both`), `mergeLog`, Figure 8 and joint-consensus commit rules, safe `nextIndex` backtracking, and offset-translated snapshot compaction and Step 6 suffix retention.

### 2. Generated Quint Contract Seam ([`src/raft.contracts.qnt`](src/raft.contracts.qnt))
Emitted by `lemmascript-quint check src/raft.ts` with zero hand-duplicated Raft math. For a verified function `f`, the generated set `f_valid` contains the results its contract permits.

### 3. Multi-Node Quint Protocol Specifications
All four specs import `src/raft.contracts.qnt` directly:
- **Core Raft §5 ([`specs/raft.qnt`](specs/raft.qnt)):** `raft_abstract` (Level 0 quorum-step) and `raft` (Level 1 9-action async RPC).
- **Snapshots & Compaction §7 ([`specs/raft_snapshot.qnt`](specs/raft_snapshot.qnt)):** Compaction racing with elections, suffix replication, and `InstallSnapshot` (including Step 6 suffix retention).
- **Joint-Consensus Membership §6 ([`specs/raft_membership.qnt`](specs/raft_membership.qnt)):** `raft_membership` (3-node swap `{s1,s2,s3} → {s3,s4,s5}`) and `raft_expansion` (3→5 expansion), both with non-voting joiner initialization (`EMPTY_CFG`) and active membership derived from replicated `Config` payloads.
- **Integrated Protocol, `DurabilityGate` & Recovery ([`specs/raft_integrated.qnt`](specs/raft_integrated.qnt)):** Combines §5+§6+§7+§8 over 4 nodes (`{s1,s2,s3}` + joiner `s4`) with distinct `disk` vs. confirmed `durable` state, pre-/post-rename persistence faults, `crashBeforeConfirm`, `failApply`, Path 2A heartbeats, compaction, `InstallSnapshot`, reconfiguration, and `ackedClientWrites`.

### 4. Production Runtime, MBT & Conformance Suite
- **Sans-I/O [`RaftNode`](src/node.ts):** Enforces the three-stage `DurabilityGate` (`confirmPersist`, `failPersist`, `confirmSnapshotRestored`, `confirmApplied`, `failApply`, `canReadLocalState`), non-voting joiner startup (`join: true`), §8 leader election no-ops, and runtime Pre-Vote / CheckQuorum.
- **Codecs, Storage, Transport & Server:** Strict versioned WAL v3 / RPC v2 codecs ([`src/codec.ts`](src/codec.ts)), crash-safe [`FileStorage`](src/storage.ts) (`tmp` + `fsync` + atomic `rename` + dir `fsync`), zero-dependency [`HttpTransport`](src/transport.ts) and `InMemoryTransport`, and async [`RaftServer`](src/server.ts) + [`KVStateMachine`](src/kv.ts) + [`src/kv-cli.ts`](src/kv-cli.ts) (enforcing persist-before-send, fail-closed halting, guarded local reads, and auto-compaction).
- **Three-Tier `quint-connect` MBT:** [`test/mbt.ts`](test/mbt.ts) (`RaftCluster` vs. `specs/raft.qnt`), [`test/mbt-node.ts`](test/mbt-node.ts) (3 `RaftNode`s vs. `specs/raft.qnt`), and zero-reconstruction [`test/mbt-integrated.ts`](test/mbt-integrated.ts) / [`test/mbt-integrated-harness.ts`](test/mbt-integrated-harness.ts) (4 `RaftNode`s + `FaultDisk` + `HistoryStateMachine` vs. `specs/raft_integrated.qnt`, comparing all 6 emitted RPC bags verbatim).
- **Runtime, Conformance & Negative-Control Tests:** [`test/raft.test.ts`](test/raft.test.ts), [`test/integration.test.ts`](test/integration.test.ts), independent `KVRefModel` conformance ([`test/state-machine-conformance.test.ts`](test/state-machine-conformance.test.ts)), and mandatory fault-injection negative controls NC-1a..NC-6 ([`test/negative-controls.test.ts`](test/negative-controls.test.ts)).

The [caller assumptions](LIMITATIONS.md#trusted-runtime--caller-assumptions) describe ownership, callbacks and guarded reads.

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
