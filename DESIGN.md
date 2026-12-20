# `raft-lemmascript` — Design & Verification Methodology

`raft-lemmascript` applies the **LemmaScript + `lemmascript-quint` + Quint** assume–guarantee methodology to the canonical distributed-systems benchmark: **Raft consensus (Ongaro & Ousterhout, Section 5)**.

Unlike standalone TLA+/Quint specs disconnected from production code—or monolithic theorem-prover developments disconnected from rapid protocol exploration—`raft-lemmascript` splits the problem along its natural mathematical seam:
- **LemmaScript (Dafny)** proves the unbounded single-node & quorum algorithms directly on runnable TypeScript for **all** cluster sizes $N \ge 1$ and **all** log lengths $L \ge 0$.
- **`lemmascript-quint`** exports those verified contracts as nondeterministic Quint oracles (`*_valid`) and automatically challenges every `//@ ensures` clause and sub-conjunct against Raft's global Figure 3 safety invariants.
- **`quint-connect` MBT** locks the runnable TypeScript `RaftCluster` engine step-by-step to the asynchronous RPC protocol.

---

## Four-Layer Verification Architecture

### 1. Unbounded Verified Core ([`src/raft.ts`](src/raft.ts) + [`src/raft.dfy`](src/raft.dfy) → 68 VCs, 0 errors)
All cluster-size-dependent and log-length-dependent Raft logic lives in runnable TypeScript with `//@` contracts, verified in Dafny with zero axioms:

1. **Log Indexing & Monotonicity:** `lastLogIndex`, `lastLogTerm`, `termAt`, `isTermMonotonic`, `logsAgreeUpTo`.
2. **Constructive Unbounded Quorum Intersection:** `isQuorum`, `countVotes`, `countBothVotes` (inclusion–exclusion bound `countVotes(a) + countVotes(b) <= a.length + countBothVotes(a, b)`), and `findQuorumOverlap` — constructively proves for **all** $N \ge 1$ that any two strict majorities share a common voter.
3. **Election Safety & Log Freshness (§5.2, §5.4.1):** `isLogUpToDate` and `canGrantVote` (term check, single-vote-per-term check, and up-to-date log check).
4. **Log Matching & Safe AppendEntries Reconciliation (§5.3):** `prevLogMatches`, `canAcceptAppend`, `findFirstConflict`, `takePrefix`, `sliceFrom`, `concatLogs`, and `mergeLog` (plus `mergeLog_preserves_committed` in `src/raft.dfy`), proving that an older/reordered RPC whose entries already match never truncates a longer follower suffix and never overwrites committed entries.
5. **Raft Figure 8 Commit Rule (§5.4.2):** `countReplicatedAt`, `canCommitIndex` (`idx > currentCommit && log[idx - 1].term === currentTerm && isQuorum(countReplicatedAt(matchIndices, idx), clusterSize)`), `computeCommitIndex` (highest commit-eligible index), and `advanceFollowerCommit`.

### 2. Generated Quint Contract Seam ([`src/raft.contracts.qnt`](src/raft.contracts.qnt))
Generated strictly via `lemmascript-quint check src/raft.ts` (consuming `lsc info --typed --bodies`):
- Lowers `LogEntry`, definitional predicates, and structural `foldl` counters (`countVotes`, `countReplicatedAt`).
- Synthesizes bounded nondeterministic oracles `canGrantVote_valid`, `isQuorum_valid`, `canAcceptAppend_valid`, `findFirstConflict_valid`, `canCommitIndex_valid`, and `computeCommitIndex_valid`.
- Zero Raft consensus math is duplicated by hand in Quint.

### 3. Two-Level Multi-Node Adversarial Protocol ([`specs/raft.qnt`](specs/raft.qnt))
Both modules import the exact same `src/raft.contracts.qnt` and enforce all four Raft Figure 3 safety invariants (`ElectionSafetyInv`, `LogMatchingInv`, `LeaderCompletenessInv`, `StateMachineSafetyInv`) plus `contractsOk`:

- **Level 0 — Quorum-Step Raft (`module raft_abstract`):**
  Abstracts election and replication handshakes into atomic steps (`elect`, `clientRequest`, `replicate`, `advanceCommit`) while still invoking every generated `*_valid` contract oracle. This collapses multi-term adversarial schedules like Raft Figure 8 from ~24 micro-RPC steps down to **8 steps**, making contract mutation fast and decisive.
- **Level 1 — Full Asynchronous RPC Raft (`module raft`):**
  Models all 9 fine-grained asynchronous actions (`timeout`, `deliverRequestVote`, `deliverVoteResponse`, `clientRequest`, `sendAppendEntries`, `deliverAppendEntries`, `deliverAppendResponse`, `advanceCommit`, `restart`) with arbitrary RPC reordering, delay, duplicate `AppendEntries` delivery, and volatile state loss on restart.
  - **3/3 `quint test` scenarios:** `normalElectionAndCommitTest`, `figure8SafetyTest`, and `reorderedAppendNoTruncationTest`.
  - **1,000 traces × 45 steps:** 0 violations, with **6/6 non-vacuity witnesses** reached (`electedLeaderWitness`, `committedEntryWitness`, `conflictOverwriteWitness`, `staleLeaderRejectedWitness`, `reorderedAppendWitness`, `figure8GuardedWitness`).

### 4. Runnable Cluster Runtime & Model-Based Testing ([`src/cluster.ts`](src/cluster.ts), [`test/mbt.ts`](test/mbt.ts))
- `RaftCluster` implements the 9 Raft transitions for arbitrary cluster sizes (`3`, `5`, `7+` nodes) by calling `src/raft.ts` directly.
- `test/mbt.ts` uses `lemmascript-quint/connect` to replay **60 Quint `--mbt` traces (2,160 verified steps)** against `RaftCluster`, asserting exact canonical equality of all node states (`currentTerm`, `votedFor`, `log`, `role`, `commitIndex`, `votesGranted`, `matchIndex`) and all 4 RPC sets (`rvReqs`, `rvResps`, `aeReqs`, `aeResps`) after every single step with 100% coverage across all 10 actions.
- `test/raft.test.ts` exercises unbounded scaling (constructive quorum intersection across $N = 1..51$, 7-node / 250-entry commit calculation) plus a controlled negative test proving that disabling the Figure 8 rule causes `RaftCluster` to violate both `LeaderCompleteness` and `StateMachineSafety`.

---

## Contract Mutation Findings (`npm run test:mutate`)

Running `lemmascript-quint mutate` against `raft_abstract` / `RaftSafety` challenges every safety guard directly at the Typed IR level—without touching `src/raft.ts`—while the implementation itself remains Dafny-verified against the weakened contract:

| Mutated Clause | What It Removes | Result | Failure Mode Rediscovered |
|---|---|---|---|
| `canGrantVote[0.0]` | `reqTerm >= currentTerm` | **Killed** (12 states) | Stale-term vote grant violates term/election safety |
| `canGrantVote[0.1]` | `reqTerm > currentTerm \|\| votedFor === "" \|\| votedFor === candidateId` | **Killed** (3 states) | Double-voting in the same term violates `ElectionSafetyInv` |
| `canGrantVote[0.2]` | `isLogUpToDate(...)` | **Killed** (14 states) | Stale candidate elected leader; violates `LeaderCompletenessInv` |
| `canAcceptAppend[0.0]` | `reqTerm >= currentTerm` | **Killed** (8 states) | Stale leader overwrites newer follower's log |
| `canAcceptAppend[0.1]` | `prevLogMatches(...)` | **Killed** (20 states) | Follower accepts inconsistent prefix; violates `LogMatchingInv` |
| `findFirstConflict[2]` | Prefix-match soundness | **Killed** (6 states) | Corrupt conflict index breaks `mergeLog` reconciliation |
| `findFirstConflict[3]` | First-divergence minimality | **Killed** (8 states) | Missed conflict point breaks `mergeLog` reconciliation |
| **`canCommitIndex[0.1]`** | **`log[idx - 1].term === currentTerm`** | **Killed** (15 states) | **Automatically rediscovers Raft Figure 8 (§5.4.2)!** Old-term majority entry committed and later overwritten |
| `canCommitIndex[0.2]` | `isQuorum(countReplicatedAt(...), clusterSize)` | **Killed** (7 states) | Minority entry committed and lost on leader change |
| `computeCommitIndex[2]` | Soundness (`res > currentCommit ==> canCommitIndex(...)`) | **Killed** (7 states) | Unqualified index committed without majority/term check |
| `canCommitIndex[0.0]` | `idx > currentCommit` | Survived | Structurally guarded by `computeCommitIndex`'s outer `res > currentCommit` bound |
| `computeCommitIndex[3]` | Maximality (`forall k > res :: !canCommitIndex(...)`) | Survived | Pure liveness/progress property—delaying commits never violates safety invariants |

Summary: **16 clauses tested — 10 killed, 2 survived, 2 emit-error (domain bounds), 2 typecheck-error (domain bounds), 0 runtime-error.**

---

## Symmetric Bug Matrix

| Bug class | Concrete example in Raft | LemmaScript (`src/raft.ts`) | Quint (`specs/raft.qnt`) | `quint-connect` MBT (`test/mbt.ts`) |
|---|---|---|---|---|
| **Subtle protocol / commit race (Figure 8)** | Leader omits `log[idx - 1].term === currentTerm` in `canCommitIndex` | Passes — weaker contract is still satisfied by code! | **Catches automatically** (`canCommitIndex[0.1]` killed in `mutate`, violating `LeaderCompletenessInv` / `StateMachineSafetyInv`) | Catches if spec has rule and runtime omits it |
| **Unbounded quorum / log bug** | Off-by-one in `mergeLog`, `findFirstConflict`, or quorum intersection past 3 nodes / 3 entries | **Catches statically for all $N \ge 1, L \ge 0$** (Dafny VC fails) | Passes on 3-node / 3-entry finite model | Passes on 3-node traces |
| **Model–code drift in cluster shell** | `RaftCluster.deliverAppendEntries` forgets to clear `votedFor` on higher term or forgets to update `matchIndex` monotonically | Passes — `raft.ts` is untouched | Passes — `raft.qnt` still updates correctly | **Catches immediately** at the exact diverging step |

---

## Explicit Trust Boundary

What remains outside the formal proof:
- **Scope of Raft modeled:** Section 5 core consensus (leader election, log replication, safety, Figure 8 commit rule, crash/restart of volatile state). Log compaction/snapshots (§7) and dynamic membership changes (§6) are not yet modeled.
- **Liveness:** All Quint properties checked here are safety invariants (plus 6 reachability witnesses); leader election liveness under partial synchrony is outside this safety proof.
- **Finite protocol bounds & empirical MBT:** `src/raft.ts` is deductively proved for all $N \ge 1, L \ge 0$; Quint checks 3-node bounded traces (1,000 traces per level); `RaftCluster` is empirically locked to `specs/raft.qnt` over 60 traces / 2,160 steps. Real network sockets, disk `fsync` durability, and React DOM rendering (`src/App.tsx`) sit outside the proof boundary.
