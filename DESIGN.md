# `raft-lemmascript` — Design & Verification Methodology

`raft-lemmascript` is a complete, runnable TypeScript Raft implementation (Sections 5, 6, and 7 of Ongaro & Ousterhout) built on **LemmaScript**, **`lemmascript-quint`**, and **Quint**:
- **LemmaScript (Dafny)** proves the unbounded consensus, snapshot-offset, and joint-quorum algorithms directly on runnable TypeScript for **all** cluster sizes $N \ge 1$ and **all** log lengths $L \ge 0$.
- **`lemmascript-quint`** exports those contracts as nondeterministic Quint oracles (`*_valid`) and automatically challenges every safety guard against global Raft invariants.
- **Sans-I/O [`RaftNode`](src/node.ts) + [`RaftServer`](src/server.ts) + [`FileStorage`](src/storage.ts) + [`HttpTransport`](src/transport.ts)** turn the verified core into a deployable multi-process Raft library locked to the Quint protocol via `quint-connect` MBT and tested under real crashes, partitions, snapshots, and membership changes.

---

## Four-Layer Architecture

### 1. Unbounded Verified Core ([`src/raft.ts`](src/raft.ts) + [`src/raft.dfy`](src/raft.dfy) → 107 VCs, 0 errors)
Verified in Dafny with zero axioms:
- **§5 Election & Quorum Math:** `isQuorum`, `countVotes`, `countBothVotes`, constructive unbounded **Quorum Intersection** (`findQuorumOverlap`), `isLogUpToDate`, `canGrantVote`.
- **§5 Log Matching & Reconciliation:** `prevLogMatches`, `canAcceptAppend`, `findFirstConflict`, `mergeLog` + `mergeLog_preserves_committed` (never truncates a longer matching suffix on reordered RPCs; never overwrites committed prefixes).
- **§5.4.2 Figure 8 Commit Rule:** `countReplicatedAt`, `canCommitIndex`, `computeCommitIndex`, `advanceFollowerCommit`, plus safe `nextIndexOnReject` backtracking.
- **§7 Log Compaction & Snapshots:** offset-translated `snapLastLogIndex`, `snapLastLogTerm`, `snapTermAt`, `snapPrevLogMatches`, `canCompactLog`, `compactLogSuffix`, `canAcceptSnapshot`, and `installSnapshotSuffix` (Step 6 suffix retention when existing log matches `(lastIncludedIndex, lastIncludedTerm)`).
- **§6 Joint-Consensus Membership Changes:** `isJointQuorum`, unbounded **Joint-Quorum Intersection** (`jointQuorum_intersects_both` proving any $C_{\text{old,new}}$ quorum intersects every $C_{\text{old}}$ quorum and every $C_{\text{new}}$ quorum), `canStartConfigChange`, `canCommitJointIndex`, `computeJointCommitIndex`.

### 2. Generated Quint Contract Seam ([`src/raft.contracts.qnt`](src/raft.contracts.qnt))
Generated strictly by `lemmascript-quint check src/raft.ts` with zero hand-duplicated Raft math.

### 3. Multi-Node Quint Protocol Specifications
All three specs import `src/raft.contracts.qnt` directly:

1. **Core Raft §5 ([`specs/raft.qnt`](specs/raft.qnt)):**
   - **Level 0 (`raft_abstract`):** Quorum-step Raft (`1,000 traces × 25 steps`, 0 violations, `figure8GuardedWitness` reached).
   - **Level 1 (`raft`):** Full 9-action async RPC Raft (`3/3` `quint test` scenarios, `1,000 traces × 45 steps`, 0 violations, **6/6 witnesses**: `electedLeaderWitness`, `committedEntryWitness`, `conflictOverwriteWitness`, `staleLeaderRejectedWitness`, `reorderedAppendWitness`, `figure8GuardedWitness`).
2. **Snapshots & Compaction §7 ([`specs/raft_snapshot.qnt`](specs/raft_snapshot.qnt)):**
   - Local compaction racing with elections, suffix replication, and `InstallSnapshot` (`1/1` `quint test`, `600 traces × 30 steps`, 0 violations, **3/3 witnesses**: `compactedWitness`, `installedSnapshotWitness`, `snapshotRetainedSuffixWitness`).
3. **Joint-Consensus Membership §6 ([`specs/raft_membership.qnt`](specs/raft_membership.qnt)):**
   - Full $\{s_1, s_2, s_3\} \to (\{s_1, s_2, s_3\}, \{s_3, s_4, s_5\}) \to \{s_3, s_4, s_5\}$ reconfiguration (`1/1` `quint test`, `600 traces × 30 steps`, 0 violations, **3/3 witnesses**: `jointEnteredWitness`, `newConfigCommittedWitness`, `newClusterLeaderWitness`).

### 4. Production Runtime Library, Dual MBT & Integration Tests
- **Sans-I/O [`RaftNode`](src/node.ts):** Returns `NodeReady { persist, messages, committedEntries, installedSnapshot }`. Enforces clean separation of consensus state from I/O (like `etcd/raft`).
- **Crash-Safe [`FileStorage`](src/storage.ts):** Persists `currentTerm`, `votedFor`, `snapshotIndex`, `snapshotTerm`, `snapshotData`, `snapshotConfig`, and `log` via temp file + `fsync` + atomic `rename` + directory `fsync`.
- **Network [`HttpTransport`](src/transport.ts) & [`InMemoryTransport`](src/transport.ts):** Zero-dependency `node:http` RPC server/client over TCP plus programmable partitionable in-memory transport.
- **[`RaftServer`](src/server.ts) + [`KVStateMachine`](src/kv.ts) + [`src/kv-cli.ts`](src/kv-cli.ts):** Serializes all node transitions, enforces **persist-before-send** (verified directly in `test/integration.test.ts`), auto-compacts logs at configurable thresholds, and serves a real multi-process HTTP KV store.
- **Dual `quint-connect` MBT:**
  - [`test/mbt.ts`](test/mbt.ts): 60 traces / **2,160 steps** locking `RaftCluster` + RPC sets to `specs/raft.qnt`.
  - [`test/mbt-node.ts`](test/mbt-node.ts): 60 traces / **2,160 steps** locking 3 independent `RaftNode` + `MemoryStorage` instances (reloading from storage on every `restart`) to `specs/raft.qnt`.
- **Integration Suite ([`test/integration.test.ts`](test/integration.test.ts)):** Exercises real `FileStorage` + `HttpTransport` 3-node & 4-node KV clusters across leader crash/disk reload, network partition/heal, automatic §7 snapshot compaction + `InstallSnapshot`, live §6 joint-consensus reconfiguration (`{s1,s2,s3} -> {s2,s3,s4}`), and persist-before-send ordering.

---

## Automated Contract Mutation Findings (`npm run test:mutate`)

Without modifying `src/raft.ts`, `lemmascript-quint mutate` drops each safety clause/conjunct at the Typed IR level and checks whether Raft's global safety invariants catch the weakened contract (**18 killed, 4 survived, 0 runtime errors** across all 3 specs):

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
| `canCompactLog[0.0]` | `compactTo > snapshotIndex` | **Killed** (29 states) | Snapshot index regression |
| **`canCompactLog[0.1]`** | **`compactTo <= commitIndex`** | **Killed** (26 states) | **Compacting uncommitted entries (§7)** |
| `canAcceptSnapshot[0.0]` | `reqTerm >= currentTerm` | **Killed** (18 states) | Stale leader installs old snapshot |
| `canAcceptSnapshot[0.2]` | `lastIncludedIndex > commitIndex` | **Killed** (30 states) | Snapshot overwrites committed state |
| `canAcceptSnapshot[0.1]` | `lastIncludedIndex > snapshotIndex` | Survived | Logically implied by `commitIndex >= snapshotIndex` + `[0.2]` |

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
- **Liveness & linearizable reads:** All Quint checks verify safety invariants (plus 12 reachability witnesses); leader election liveness under partial synchrony and ReadIndex/lease-read optimizations are outside this safety proof.
- **Bounded protocol models & empirical MBT:** `src/raft.ts` is deductively proved for all $N \ge 1, L \ge 0$; Quint simulates finite cluster instances (3 nodes for §5/§7, 5 nodes for §6); `RaftCluster` and `RaftNode` are empirically locked to `specs/raft.qnt` across 120 combined traces / 4,320 steps.
- **OS, filesystem, and UI layers:** Node.js `fs.fsync` / kernel disk durability semantics, TCP/HTTP transport framing, `JSON.parse`/`JSON.stringify` serialization, and React DOM rendering (`src/App.tsx`) sit outside the formal proof boundary.
