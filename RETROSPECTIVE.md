# Raft: LemmaScript + Quint Retrospective

Building [`raft-lemmascript`](README.md) tested the **LemmaScript + `lemmascript-quint` + Quint** workflow on a significantly harder systems domain than earlier CRUD/queue apps: full Section 5–7 Raft consensus (leader election, log replication, the Figure 8 commit rule, crash-safe disk persistence, log compaction / `InstallSnapshot`, and joint-consensus dynamic membership changes) running as a real multi-node TypeScript library over HTTP.

This retrospective records an honest account of what each verification layer actually caught during development, what slipped past formal verification and was caught by integration tests, and where the approach still carries friction.

---

## 1. What `lemmascript-quint` and Quint Actually Caught

The strongest genuine discoveries in this session came not from the first green simulation run, but from **non-vacuity witnesses**, **MBT action-coverage counts**, and **automated contract mutation (`lemmascript-quint mutate`)**:

1. **Vacuous protocol coverage hiding behind 1,000 passing traces.**
   The first version of [`specs/raft.qnt`](specs/raft.qnt) passed 1,000 simulated traces × 45 steps with zero `RaftSafety` violations. Without non-vacuity witnesses, it would have looked complete. Instead, the witness check immediately warned that neither `figure8GuardedWitness` nor `reorderedAppendWitness` had fired in any trace. Inspecting [`test/mbt.ts`](test/mbt.ts)’s action-coverage report exposed the cause:
   - Out of 1,728 replayed steps, `deliverRequestVote` (702), `timeout` (473), and `restart` (335) accounted for 87% of all transitions, while `deliverAppendResponse` fired only **3 times** across 60 traces.
   - Because `step` picked `leader` and `target` blindly from `NODE_SET`, `sendAppendEntries` failed its guard 7 out of 9 times, creating a severe simulator bias against log replication.
   - Eliminating pure stuttering no-ops and filtering `nondet` domains to enabled nodes raised `deliverAppendResponse` 12× and hit all 6/6 witnesses without removing any reachable Raft state.

2. **A term-ceiling modeling blind spot masking the Raft Figure 8 bug.**
   Even after fixing the Level 1 RPC spec, the first mutation run against `raft_abstract` reported `canCommitIndex[0.1]` (`log[idx - 1].term === currentTerm` — the Raft §5.4.2 Figure 8 rule) as **survived**. Tracing why revealed that `elect` picked `term` uniformly from `1..MAX_TERM`, jumping straight to Term 5 on step 1 and starving the model of the 4 sequential terms needed to trigger Figure 8. Switching candidate term selection to sequential progression (`1`, `hi`, `hi + 1`) immediately turned `canCommitIndex[0.1]` into a **15-state counterexample** violating `LeaderCompletenessInv` and `StateMachineSafetyInv`.

3. **An implicit bounds assumption in the protocol spec.**
   Running `mutate` on `findFirstConflict` initially hit a Quint `runtime-error` on `findFirstConflict[2]` because `applyMerge` sliced `t.log` at `prevIdx + conflict`, implicitly trusting `findFirstConflict[2]` to keep `prevIdx + conflict <= t.log.length()`. Making that check explicit in `raft_abstract` turned the runtime crash into a clean 6-state contract violation (`0 runtime-error` across all 30 tested clauses).

4. **Mechanical confirmation of 19 load-bearing safety guards — and genuinely redundant/scoped ones.**
   Across all three specs (`specs/raft.qnt`, `specs/raft_snapshot.qnt`, `specs/raft_membership.qnt`), `lemmascript-quint mutate` mutates the **emitted Quint contract oracles** (`*_valid`) without touching [`src/raft.ts`](src/raft.ts) and automatically rediscovered all three canonical Raft safety bugs. (To be precise: the mutation runner checks mutated Quint contracts against global protocol invariants—it does *not* verify the unchanged TypeScript bodies in Dafny against each mutated contract. For equality postconditions like `canCommitIndex`, dropping a conjunct from `\result === (...)` actually makes Dafny reject the unchanged body; the mutation result instead shows that if *both* the implementation and its contract omitted that guard, Dafny would verify the weaker pair while Quint catches the protocol failure):
   - **Raft §5.4.2 Figure 8:** dropping `log[idx - 1].term === currentTerm` killed in 15 states (`raft_abstract`) and 24 states (`raft_membership`).
   - **Raft §6 Disjoint-Majorities Split-Brain:** dropping either `isQuorum(oldVotes, oldSize)` or `(!inJoint || isQuorum(newVotes, newSize))` in `isJointQuorum` killed in 9 and 25 states (`ElectionSafetyInv`).
   - **Raft §7 Unapplied Compaction, Snapshot-Boundary Mismatch & Stale Snapshots:** dropping `compactTo > snapshotIndex`, `compactTo <= lastApplied`, `compactTo === snapshotAppliedIndex`, `reqTerm >= currentTerm`, or `lastIncludedIndex > commitIndex` killed in 25, 7, 22, 20, and 26 states (`SnapshotSafety`).
   - Conversely, the surviving clauses are authentic structural signals rather than weak invariants: `canCompactLog[0.1]` (`compactTo <= commitIndex`) is implied by `lastApplied <= commitIndex` plus `[0.2]`; `canAcceptSnapshot[0.1]` (`lastIncludedIndex > snapshotIndex`) is implied by `commitIndex >= snapshotIndex` plus `[0.2]`; `canCommitIndex[0.0]` (`idx > currentCommit`) is masked by `computeCommitIndex`’s outer `res > currentCommit` bound; and the two fixed-membership config-validity guards (`canCompactLog[0.4]`, `canAcceptSnapshot[0.3]`) are exercised directly in NC-5a until the integrated M4 model combines joiners with snapshots.

---

## 2. What LemmaScript (Dafny) Actually Caught

[`src/raft.ts`](src/raft.ts) + [`src/raft.dfy`](src/raft.dfy) + [`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy) discharged **243 verification conditions with 0 errors and 0 axioms** across arbitrary cluster sizes $N \ge 1$ and arbitrary log lengths $L \ge 0$.

Honest assessment of what Dafny did and did not catch:
- **What it caught:** Missing caller-visible postconditions on `findFirstConflict` when `mergeLog` called `takePrefix(log, prevLogIndex + conflict)` and `sliceFrom(entries, conflict)` (requiring verified function-level `ensures` and an explicit index-shift proof in `mergeLog_ensures`), missing `decreases` measures on four recursive lemmas, and a triggerless `forall` in `countBothVotesZero`.
- **What it guaranteed beyond finite models:** Constructive unbounded quorum intersection (`findQuorumOverlap`), joint-quorum intersection (`jointQuorum_intersects_both`), committed-prefix preservation (`mergeLog_preserves_committed`), and offset-translated snapshot indexing (`snapTermAt`, `compactLogSuffix`, `installSnapshotSuffix` Step 6 retention).
- **What it did *not* catch:** Because `src/raft.ts` was written straight from the Raft paper in a clean pass, Dafny did not uncover an unexpected algorithmic bug in the TypeScript body itself. Its value was turning informal paper claims ("any two majorities overlap", "snapshot offset arithmetic never drops a suffix entry") into machine-checked unbounded theorems and cleanly-typed Quint oracles.
- **Toolchain friction:** Just as in Folio, LemmaScript emits standalone `lemma fn_ensures(...)` rather than function-level `ensures`, so helper functions like `mergeLog` that depend on another helper’s bounds required adding verified `ensures` directly to the generated `function` headers in [`src/raft.dfy`](src/raft.dfy) (strictly additions-only, preserved across `lsc regen`).

---

## 3. What Ordinary Integration Testing Caught (Outside the Formal Boundary)

The single most consequential real bug of the entire session lived in the **async runtime shell**, completely outside Dafny, Quint, and synchronous `RaftNode` MBT:

- **Async queue self-deadlock in [`RaftServer.propose()`](src/server.ts):**
  The initial implementation of `RaftServer.propose()` returned the commit-waiting `Promise` *inside* `this.enqueue(async () => { ... return promise; })`. Because `this.queue` chained on the returned promise, `propose()` held the internal serialization queue open while waiting for `AppendEntriesResp` RPCs that were queued behind `propose()` itself — causing every client proposal to time out in deadlock.
- **Why formal verification missed it:** Dafny checks pure functions in `src/raft.ts`; Quint models abstract protocol steps; and [`test/mbt-node.ts`](test/mbt-node.ts) drives the sans-I/O `RaftNode.stepMessage()` synchronously. None of those layers exercised `RaftServer`’s JavaScript `Promise` queue.
- **What caught it:** [`test/integration.test.ts`](test/integration.test.ts) caught the deadlock on the very first run (`propose k1 failed: Commit timeout`). Splitting `enqueue` so it only serializes state mutation + `processReady` and awaiting the commit promise outside the queue fixed it immediately.

This mirrors the central lesson from Folio’s retrospective (where a JSON key-ordering bug caused an infinite "Saving" loop outside the CRDT proof): **formal verification closes algorithmic and protocol-design risks, while async concurrency, serialization, and OS/network boundary bugs still require real integration testing.**

---

## 4. Evidence Summary & Honest Scope

| Layer | Evidence | What It Establishes | What It Leaves Out |
|---|---|---|---|
| **LemmaScript / Dafny** | 243 verified, 0 errors, 0 axioms | Unbounded §5/§6/§7 pure helper functions, semantic `EntryPayload`, member uniqueness, $O(\log n)$-stack prefix config lookup, three-stage `DurabilityGate` & post-persistence RPC authorization, and compaction/restart/`InstallSnapshot`/ambiguous-persist recovery equivalence (`proofs/raft_recovery.dfy`) for all $N \ge 1, L \ge 0$ | Multi-node interleavings, `RaftNode` imperative wiring, concrete V8 JSON codec, async I/O, disk/network |
| **Quint (3 specs, 5 modules)** | 6/6 `quint test`, 3,800 traces, 18/18 enforced observations, 0 violations | Multi-node safety invariants across §5, §7, §6 (3-node swap & 3→5 expansion) under bounded randomized simulation | Exhaustive state-space proof (TLC) and liveness/progress under partial synchrony |
| **`lemmascript-quint mutate`** | 30 clauses tested: 19 killed, 7 survived, 2 emit-error, 2 typecheck-error, 0 runtime-error | Checks each emitted Quint contract clause against global safety invariants (19 load-bearing safety clauses killed; 2 `emit-error` on `findFirstConflict[0..1]` and 2 `typecheck-error` on `computeCommitIndex[0..1]` when return-range bounds are dropped) | Does not re-verify mutated contracts in Dafny; liveness clauses (e.g., `computeCommitIndex[3]` maximality) cannot be killed by safety-only invariants |
| **Dual `quint-connect` MBT** | 180 traces / 7,657 steps (`RaftCluster` + 3 real `RaftNode` + `MemoryStorage`), 0 diffs | Step-by-step conformance of `RaftNode` (including real `AppendEntriesResp` successes/rejections, `advanceCommit()`, outgoing messages with semantic `EntryPayload`, `nextIndex` bounds, and reload) and `RaftCluster` to `specs/raft.qnt` (§5) | `specs/raft_snapshot.qnt`, `specs/raft_membership.qnt`, and §8 election no-ops are not yet replayed via MBT against `RaftNode` |
| **Unit, Integration & Conformance Suite** | 53/53 passing (`FileStorage` + `InMemoryTransport` + real `node:http` `HttpTransport` + independent `KVRefModel`) | Real crash/disk reload, three-stage `DurabilityGate` (Path 2A heartbeats, Path 2B zero-effect isolation, `restore_pending`, post-persistence RPC auth & non-mutating divergent rejection, sequential batch apply & client completion, `failApply()` dirty-read blocking & committed-prefix recovery, ambiguous post-rename `EIO` recovery, NC-3/NC-4), WAL v3 & RPC v2 boundary codec validation (`src/codec.ts`, NC-1a), independent `KVRefModel` & `assertStateMachineContract` adversarial conformance (60 randomized traces + NC-2/NC-2b/NC-2c), full-cluster restart via §8 no-op, persistence & dir-`fsync` failure injection, §9.6 Pre-Vote + CheckQuorum asymmetric & 5-node partition recovery, auto-compaction + empty/duplicate-config rejection (NC-5a) + explicit-capture-index mismatch rejection (NC-5b/NC-5) + 20,001-entry stack-safe recovery/compaction, 3→5 expansion + non-joint empty-`newMembers` precondition coverage + removed-follower lease guard, custom `StateMachine` in-place restart & entry-payload isolation, mutation CI gate | Multi-process `SIGKILL` power-loss testing in CI (run via `demo:cluster`), real disk corruption/torn fsyncs, long-haul chaos fuzzing |

---

## 5. What Pushing Even Deeper Would Look Like

If we revisit `raft-lemmascript`, the highest-leverage deepenings are concrete and narrow:
1. **Exhaustive TLC + Liveness on `raft_abstract` / `raft_membership`:** Move from 1,000-trace randomized simulation to 100% exhaustive TLC state-space verification and add weak-fairness liveness properties (which would also kill `computeCommitIndex[3]`).
2. **RPC-level MBT for Snapshots (§7) and Membership (§6):** Extend `test/mbt-node.ts` to replay `InstallSnapshot` and joint-consensus reconfiguration traces directly against `RaftNode` + `FileStorage`.
3. **Async MBT driving `RaftServer` directly (Folio-`mbt-sync` style):** Replay interleaved RPCs, timer ticks, storage delays, and `propose()` calls through the actual `RaftServer` async queue — the exact layer where the `propose()` deadlock lived.
4. **Performance-oriented log representation:** Replace recursive `slice(1)` helpers (`takePrefix`, `sliceFrom`, `concatLogs`) with slice/index-based implementations proved equivalent to the same contracts so large logs (thousands of entries before snapshot) avoid quadratic copying.
