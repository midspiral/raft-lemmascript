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
   - Conversely, the surviving clauses are authentic structural signals rather than weak invariants: `canCompactLog[0.1]` (`compactTo <= commitIndex`) is implied by `lastApplied <= commitIndex` plus `[0.2]`; `canAcceptSnapshot[0.1]` (`lastIncludedIndex > snapshotIndex`) is implied by `commitIndex >= snapshotIndex` plus `[0.2]`; `canCommitIndex[0.0]` (`idx > currentCommit`) is masked by `computeCommitIndex`’s outer `res > currentCommit` bound; and the two fixed-membership config-validity guards (`canCompactLog[0.4]`, `canAcceptSnapshot[0.3]`) are exercised directly in NC-5a and `specs/raft_integrated.qnt` (`joinerRefusesEmptyCompactObs`).

---

## 2. What LemmaScript (Dafny) Actually Caught

[`src/raft.ts`](src/raft.ts) + [`src/raft.dfy`](src/raft.dfy) + [`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy) discharged **237 verification conditions with 0 errors and 0 axioms** across arbitrary cluster sizes $N \ge 1$ and arbitrary log lengths $L \ge 0$.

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

[What is proved?](VERIFICATION.md) connects the current guarantees to their proof statements, assumptions and runtime tests. The examples above describe discoveries during development.

## 5. What Pushing Even Deeper Would Look Like

If we revisit `raft-lemmascript`, the highest-leverage deepenings are concrete and narrow:
1. **Exhaustive TLC + Liveness on `raft_abstract` / `raft_membership`:** Move from randomized simulation to 100% exhaustive TLC state-space verification and add weak-fairness liveness properties (which would also kill `computeCommitIndex[3]`).
2. **Async MBT driving `RaftServer` directly (Folio-`mbt-sync` style):** Replay interleaved RPCs, timer ticks, storage delays, and `propose()` calls through the actual `RaftServer` async queue — the exact layer where the `propose()` deadlock lived.

---

## 6. The Verification Redesign (Moving the Boundary)

Subsequent rounds of independent adversarial review surfaced recurring P0/P1 bugs even while every helper proof, Quint trace, and MBT replay passed. None of those failures broke an existing Dafny theorem; each lived in a distinction that existed only in the unverified runtime:

- **Entry semantics collapsed into strings:** Untagged or legacy configuration entries could be misread as application commands (producing split brain and data loss), internal commands like `__raft_noop__` collided with client writes, and mutating all 434 outgoing commands to `noop` still passed [`test/mbt-node.ts`](test/mbt-node.ts).
- **Four states collapsed into one:** Logical log history, physical disk, confirmed durable state, and applied state were not separated. Failed saves left mutated state in memory where retransmitted RPCs could acknowledge undurable entries; directory `fsync` errors were swallowed; compacting with a stale snapshot lost committed writes because capture index was untracked; restarting a custom state machine without `reset()` duplicated committed effects; and apply failures left dirty state readable.
- **Bootstrap vs. joiner membership collapsed:** Restarting an original voter with empty storage reconstructed voters from all known peers (causing split brain at the same term and index), and non-voting joiners could compact an empty-config prefix and distribute an empty snapshot configuration.

### What changed the trajectory

1. **Designing and reviewing the theorems on paper first ([`DESIGN_VERIFICATION.md`](DESIGN_VERIFICATION.md)).**
   Three review passes on the design proposal caught over a dozen specification and lowering defects before writing M1–M4 code — including modeling the full logical log separately from `commitIndex`, distinguishing cluster genesis from joiner startup, binding snapshot bytes to an exact capture index, preserving absolute indices in abstract application history, adding a no-persistence Path 2A for heartbeats, representing `restore_pending` explicitly, modeling ambiguous post-rename disk outcomes, and checking `lemmascript-quint` non-recursive lowering feasibility up front. Once implementation began, the architecture never needed redesign.
2. **Moving three abstractions into the verified boundary.**
   - First-class semantic `EntryPayload` (`"command" | "config" | "noop"`) + unique-member config validation + strict versioned WAL v3 / RPC v2 codecs ([`src/codec.ts`](src/codec.ts)).
   - Unbounded recovery equivalence over an abstract `StateMachineSpec<S>` ([`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy)), paired with executable conformance tests against an independent `KVRefModel` ([`test/state-machine-conformance.test.ts`](test/state-machine-conformance.test.ts)).
   - The three-stage `DurabilityGate` (`ready | awaiting_persist | halted`, `synced | restore_pending`) with post-persistence RPC authorization, ambiguous post-rename recovery safety (resetting `commitIndex` to `disk.snapshotIndex`), and asymmetric exception atomicity: Stage 1 faults roll back and halt, whereas post-persistence deferred-authorization faults halt while *retaining* confirmed durable state so memory cannot diverge from disk.
3. **Zero-reconstruction integrated MBT and mandatory negative controls.**
   [`test/mbt-integrated.ts`](test/mbt-integrated.ts) replays [`specs/raft_integrated.qnt`](specs/raft_integrated.qnt) against 4 real `RaftNode` + `FaultDisk` + `HistoryStateMachine` instances while pulling all 6 RPC bags and client completions verbatim from `RaftNode` emissions (zero reconstructed RPCs). [`test/negative-controls.test.ts`](test/negative-controls.test.ts) injects concrete historical faults (`NC-1a`..`NC-6`) to prove the codecs, MBT harness, `KVRefModel`, `DurabilityGate`, compaction guards, and mutation CLI fail loudly.

### Verifier and runtime-envelope blind spots uncovered during the redesign

Even while building the stronger boundary, review uncovered blind spots in both the verifier and the unmodeled JS runtime:

- **Reconstructed MBT outputs:** Before the integrated harness, [`test/mbt-node.ts`](test/mbt-node.ts) synthesized outgoing responses and requests from Quint, allowing 100% inverted vote decisions, stripped `AppendEntries` payloads, and rewritten entry kinds to pass every step.
- **Sticky authorization ledgers and false-positive witnesses:** In [`specs/raft_integrated.qnt`](specs/raft_integrated.qnt), `EffectAuthorizationInv` initially accumulated authorized messages forever — missing a halted follower re-emitting a previously consumed acknowledgment until the ledger was derived each step from the pre-transition network bag plus newly authorized emissions. Separately, `LogMatchingInv` needed full prefix agreement (not per-index term checks), and two non-vacuity observations (`noopRecoversPriorCommitObs` and `batchApplyWithNoOpObs`) initially fired on unintended paths.
- **Unmodeled V8/JS runtime mechanics:** Dafny-verified linear recursive scans (`lastConfigOffsetInPrefix`, `findFirstConflict`, `computeCommitIndex`, `computeJointCommitIndex`) proved total for all $L \ge 0$ yet overflowed the V8 call stack at 20,001 entries until rewritten as verified $O(\log n)$-stack divide-and-conquer. Likewise, [`KVStateMachine`](src/kv.ts) silently lost key `__proto__` across JSON snapshot compaction despite abstract codec round-trip proofs, and a reused log index across leadership terms allowed an old proposal's timeout callback to evict a replacement waiter in [`RaftServer.propose()`](src/server.ts).
- **Proof-to-doc drift:** Repeating hardcoded VC, trace, and test counts across six documents produced repeated documentation inaccuracies. Consolidating guarantees into [VERIFICATION.md](VERIFICATION.md) with symbol-checked `#L...` source anchors enforced by [`.github/scripts/check-doc-links.mjs`](.github/scripts/check-doc-links.mjs) and [`.github/workflows/docs.yml`](.github/workflows/docs.yml) replaced manual bookkeeping with a fast CI check.

After closing M1–M4 and the two deferred runtime issues (stack-safe scans/exception atomicity and reused-index proposal timers), adversarial review shifted from production consensus bugs to tightening the verification harnesses themselves — the strongest signal that the verification boundary finally matched the system's real failure modes.
