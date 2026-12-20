# `raft-lemmascript` — Verified Raft Consensus in Runnable TypeScript

A consensus case study built on [**LemmaScript**](https://github.com/midspiral/LemmaScript) + [**`lemmascript-quint`**](https://github.com/midspiral/lemmascript-quint) + [**Quint**](https://quint-lang.org/), proving the unbounded core of the Raft consensus algorithm (Section 5 of Ongaro & Ousterhout) in runnable TypeScript, checking all Raft Figure 3 safety invariants under adversarial RPC networks, locking the production `RaftCluster` engine step-by-step via `quint-connect` MBT, and **automatically rediscovering the Raft Figure 8 safety bug via contract mutation testing**.

Read [DESIGN.md](DESIGN.md) for the four-layer verification architecture, the two-level Quint protocol (`raft_abstract` + `raft`), the full contract-mutation table (including the automated Figure 8 counterexample), and the explicit trust boundary.

## Try the Interactive Cluster & Figure 8 Visualizer

```sh
npm install
npm run dev
```

Open the local URL printed by Vite to step through **Raft Figure 8 (§5.4.2)**, **Reordered AppendEntries (§5.3)**, and **Stale Leader & Log Up-To-Date Fencing** — or toggle **`Figure 8 Rule: OFF (Buggy Mutant)`** to watch `Leader Completeness` and `State Machine Safety` fail live on the real `RaftCluster` engine.

## Division of Labor

1. **Unbounded Consensus Core ([src/raft.ts](src/raft.ts) → LemmaScript / Dafny, 68 VCs, 0 errors):**
   - **Constructive Unbounded Quorum Intersection (`findQuorumOverlap` + `countBothVotes`):** proves for *all* cluster sizes $N \ge 1$ that any two strict majorities share at least one voting node, returning the leftmost overlap witness.
   - **Election Safety & Log Up-To-Date Guard (`isLogUpToDate`, `canGrantVote`):** term monotonicity, single-vote-per-term guard, and §5.4.1 log-freshness comparison.
   - **Safe AppendEntries Reconciliation (`prevLogMatches`, `canAcceptAppend`, `findFirstConflict`, `mergeLog` + `mergeLog_preserves_committed`):** proved for all log lengths $L \ge 0$ to preserve already-matching suffixes on reordered RPCs (§5.3) and never overwrite committed prefixes.
   - **Raft Figure 8 Commit Rule (`canCommitIndex`, `computeCommitIndex`, `advanceFollowerCommit`):** only advances `commitIndex` for majority-replicated entries created in `currentTerm`.
2. **Generated Quint Contract Seam ([src/raft.contracts.qnt](src/raft.contracts.qnt) via `lemmascript-quint`):**
   - Zero duplicated Raft math in Quint: exports `LogEntry`, structural `foldl` counters (`countVotes`, `countReplicatedAt`), `*_requires` / `*_ensures`, and bounded nondeterministic oracles (`canGrantVote_valid`, `isQuorum_valid`, `canAcceptAppend_valid`, `findFirstConflict_valid`, `computeCommitIndex_valid`).
3. **Two-Level Multi-Node Protocol ([specs/raft.qnt](specs/raft.qnt) → Quint):**
   - **Level 0 (`raft_abstract`):** quorum-step Raft where multi-term failure scenarios like Raft Figure 8 sit at depth 8 — enabling `lemmascript-quint mutate` to kill all core safety clauses, including automatically rediscovering the **Raft Figure 8 bug** (`canCommitIndex[0.1]`) in a 15-state counterexample.
   - **Level 1 (`raft`):** full 9-action asynchronous RPC protocol (reordering, delay, duplication, crash/restart) checking `ElectionSafetyInv`, `LogMatchingInv`, `LeaderCompletenessInv`, and `StateMachineSafetyInv` with 3/3 `quint test` scenarios and 6/6 non-vacuity witnesses (`electedLeaderWitness`, `committedEntryWitness`, `conflictOverwriteWitness`, `staleLeaderRejectedWitness`, `reorderedAppendWitness`, `figure8GuardedWitness`).
4. **Runnable Cluster Engine ([src/cluster.ts](src/cluster.ts)) + Lossless MBT ([test/mbt.ts](test/mbt.ts)):**
   - Replays **60 Quint `--mbt` traces (2,160 verified steps)** step-by-step against the real TypeScript `RaftCluster` + `src/raft.ts` with 0 mismatches and 100% action coverage across all 10 actions (`init` + 9 Raft transitions), plus unit tests scaling up to 51-node quorum intersection and 7-node / 250-entry logs.

## Commands

```sh
npm run dev           # Interactive Raft & Figure 8 visualizer (Vite)
npm run build         # Typecheck + production bundle
npm run verify:core   # Dafny verification of src/raft.ts (68 VCs, 0 errors)
npm run quint:check   # lemmascript-quint check + quint test + Level 0 & Level 1 simulation + 6 witnesses
npm test              # Quorum intersection (N=1..51), Figure 8 safe vs buggy, 7-node / 250-entry tests
npm run test:mbt      # 60 traces / 2,160 steps via lemmascript-quint/connect
npm run test:mutate   # Clause & sub-conjunct mutation suite (automatically kills Figure 8 mutant!)
npm run verify:all    # Everything end-to-end
```
