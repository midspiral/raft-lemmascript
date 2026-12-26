# What is proved about `raft-lemmascript`?

**Dafny proves local Raft rules and recovery equivalence.** The proofs have no fixed bound on log length or cluster size. Quint checks multi-node safety on bounded traces. Tests exercise the TypeScript server. There is no end-to-end proof of the running cluster.

## Can a snapshot safely replace the log prefix?

Suppose four entries have committed and the node has applied the first three.

| Log index | Entry | Effect |
| --- | --- | --- |
| 1 | No-op | Occupies an index |
| 2 | Command A | The application receives A at index 2 |
| 3 | Configuration C | Changes the voting configuration |
| 4 | Command B | Awaits application |

A snapshot at 3 records the state after A and configuration C. On restart, the node restores this snapshot. Once it learns that 4 is committed, it applies B **at index 4**. If the snapshot already included B but carried the label 3, replay could apply B twice.

The **[compaction theorem][compact]** says that restoring a snapshot and replaying the suffix gives the same application state as replaying from the beginning. This holds at every index from the snapshot boundary through the commit index. Compaction also preserves effective membership.

This assumes a [valid log representation][rep] and deterministic application. The [compaction guard][guard] checks that the capture and compaction indices match, that the entries are committed and applied, and that membership is valid. The [live compaction proof][live] also requires that encoding and decoding the state at `lastApplied` returns that same state. The guard cannot establish that from the bytes alone.

## What else does Dafny prove?

LemmaScript translates the [pure TypeScript functions and their contracts][core] to Dafny. The [companion proofs][proofs] use those functions in models of storage and application state. Each claim holds for all inputs satisfying its premises.

| Question | Proved result and its scope |
| --- | --- |
| Which voters overlap? | [Two majorities][quorum] over the same voter list share a voter. A [joint quorum][joint] intersects every old majority and every new majority, possibly through different voters. |
| Which index can a leader commit directly? | Given replication indices, [ordinary][commit] and [joint][jointcommit] searches choose the highest current-term entry above the commit index with the required quorum. Otherwise the index stays unchanged. |
| Can a delayed append truncate a matching log? | [Merge][merge] keeps the whole local log when all incoming terms match. Otherwise it replaces the suffix from the first conflicting or missing entry. [Committed-prefix preservation][prefix] assumes term agreement wherever the request overlaps committed entries. |
| What survives a restart? | [Restoring and replaying][restart] through a re-established committed index gives the same application state as full replay, with original command indices. [Membership lookup][config] agrees with processing configuration entries in order. |
| What if a follower installs a snapshot? | Given the correct boundary term, state and membership for the supplied prefix, [installation][install] preserves recovery at that boundary. The node treats any retained local suffix as uncommitted. |
| What if a save reports an error and its outcome is unknown? | [Recovery][ambiguous] works from either complete image, old or new. On restart the node resets its commit index to the snapshot index in that image. Consensus must establish any further committed prefix. Torn or corrupt images fall outside this model. |

## When may a node reply?

The abstract durability gate models vote, append and snapshot responses. If durable state is unchanged, [authorized replies can go out immediately][immediate]. If it changes, [the gate withholds replies until persistence is confirmed][gate]. A successful append acknowledgment requires [exact agreement][agreement] on the requested entries beyond the snapshot boundary, including their payloads.

The gate assumes a valid next log, a nondecreasing commit index and preservation of already applied entries when no restore is needed. It filters unauthorized replies by construction. The TypeScript handlers must establish these premises and invoke the gate correctly.

While a snapshot awaits restoration, the gate blocks entry application, compaction and guarded reads. In the model, reporting a save or apply failure halts the node and blocks guarded reads until recovery.

The [client completion guard][client] requires the next applicable entry to match the proposal’s index, term and command. A [server regression test][waiter] checks that an old timeout cannot cancel a new proposal at the same index.

## How is the rest checked?

- **Bounded simulation.** [Quint][integrated] checks election safety, log matching, leader completeness, state machine safety, recovery, response authorization and acknowledged writes. The integrated model uses four nodes, a maximum term of 3 and a maximum log index of 5. [Separate membership scenarios][membership] include expansion from three to five voters.
- **Implementation tests.** [Trace replay][replay] compares actual `RaftNode` messages and state with the model. The harness manages proposals and simulated storage. [Integration tests][integration] exercise the real server, timers, files and HTTP. [Conformance tests][kv] check the concrete state machine’s snapshot and reset behavior.
- **Limits.** Guarded reads can still be stale. The results do not establish linearizable reads, exactly-once client retries, eventual progress, or filesystem durability. They rely on the translation and proof tools and on the [runtime assumptions][limits].

## Reproducing the checks

With the [CI toolchain][ci] installed, `npm run verify:core` checks the Dafny proofs. In each linked lemma, `requires` lists the premises and `ensures` states the conclusion.

| Command | Evidence |
| --- | --- |
| `npm run quint:check` | Bounded scenarios and simulated traces |
| `npm run test:mbt` | Trace replay against TypeScript |
| `npm test` | Runtime, conformance and fault-injection tests |
| `npm run test:mutate` | Whether weakening selected Quint contracts reveals protocol violations |

[compact]: proofs/raft_recovery.dfy#L525 "lemma compaction_preserves_recovery_equivalence"
[live]: proofs/raft_recovery.dfy#L661 "lemma live_compaction_corollary"
[rep]: proofs/raft_recovery.dfy#L415 "ghost predicate RepresentsLogicalLog"
[guard]: src/raft.dfy#L749 "lemma canCompactLog_ensures"
[core]: src/raft.ts
[proofs]: proofs/raft_recovery.dfy
[quorum]: src/raft.dfy#L339 "lemma findQuorumOverlap_ensures"
[joint]: src/raft.dfy#L853 "lemma jointQuorum_intersects_both"
[commit]: src/raft.dfy#L634 "lemma computeCommitIndex_ensures"
[jointcommit]: src/raft.dfy#L945 "lemma computeJointCommitIndex_ensures"
[merge]: proofs/raft_recovery.dfy#L122 "lemma mergeLog_preserves_semantic_entries"
[prefix]: src/raft.dfy#L567 "lemma mergeLog_preserves_committed"
[restart]: proofs/raft_recovery.dfy#L819 "lemma restart_preserves_recovery_equivalence"
[config]: proofs/raft_recovery.dfy#L327 "lemma effectiveConfigAfterPrefix_matches_fold"
[install]: proofs/raft_recovery.dfy#L856 "lemma installSnapshot_preserves_recovery_equivalence"
[ambiguous]: proofs/raft_recovery.dfy#L1542 "lemma ambiguous_persist_recovery_safety"
[immediate]: proofs/raft_recovery.dfy#L1360 "lemma durabilityGate_path2A_immediate_release"
[gate]: proofs/raft_recovery.dfy#L1404 "lemma durabilityGate_effect_soundness"
[agreement]: proofs/raft_recovery.dfy#L1251 "lemma appendResponse_requires_exact_durable_agreement"
[client]: src/raft.dfy#L1171 "lemma canCompleteClientProposal_ensures"
[waiter]: test/integration.test.ts#L1544 "reused log index across leadership terms"
[integrated]: specs/raft_integrated.qnt#L2243 "val ElectionSafetyInv"
[membership]: specs/raft_membership.qnt
[replay]: test/mbt-integrated-harness.ts
[integration]: test/integration.test.ts
[kv]: test/state-machine-conformance.test.ts
[limits]: LIMITATIONS.md#trusted-runtime--caller-assumptions
[ci]: .github/workflows/verify.yml
