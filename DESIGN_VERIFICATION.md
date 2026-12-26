# Verification Architecture Redesign (`DESIGN_VERIFICATION.md`)

> **Historical proposal.** This document records the design before implementation. See [What is proved?](VERIFICATION.md) for the resulting guarantees and their assumptions.
> **Baseline:** `raft-lemmascript` at `ddefc18` (all 33 tests, 107 Dafny VCs, 3,800 Quint traces, 7,657 MBT steps, 3 enforced mutation gates, and 4-process `demo:cluster` passing).

---

## 1. Executive Summary & Design Principle

Across four independent reviews of `raft-lemmascript`, we proved 107 Dafny verification conditions, simulated 3,800 Quint traces, enforced 26 contract-mutation checks, and replayed 7,657 MBT steps—yet repeatedly discovered real correctness bugs in the seams *between* those layers:

- A `KVStateMachine` write to key `"__proto__"` was acknowledged, readable, and then silently lost after automatic snapshot compaction.
- Untagged entries from legacy WALs or mixed-version `AppendEntries` RPCs were interpreted as application commands, causing split brain and bricking reconfigured joiners despite verified quorum proofs.
- A failed `storage.save()` left mutated consensus state in memory so a subsequent RPC acknowledged undurable entries without saving again.
- Restarting a custom `StateMachine` without `reset()` replayed committed entries onto dirty state and duplicated effects.
- Removing all 434 outgoing log entries—or turning all 434 application commands into no-ops—still passed 5,497 `RaftNode` MBT replay steps.

These failures share one structural root cause: **the verified kernel currently knows only about term/index arithmetic on untyped log arrays, while entry semantics, recovery equivalence, durability gating, and effect release exist only in unverified imperative glue.**

### Core Principle

> **Every externally observable effect must be justified by the corresponding durable protocol history, and recovery must preserve the meaning of that history.**

### Foundational State Separation

To state sound theorems without conflating distinct phases of a node's execution, this design explicitly separates **four distinct concepts** per node (plus the cluster's immutable genesis membership):

1. **Full Logical Log (`L: seq<LogEntry>`, 1-based indices `1..|L|`):** The node's complete logical entry sequence—including both committed entries (`1..commitIndex`) and uncommitted tail entries (`commitIndex+1..|L|`), which in Raft §6 already determine active voting membership.
2. **Durable Storage State (`disk` vs. confirmed `durable`):**
   - `durable` is the last `DurableState` confirmed persisted on stable storage by a successful `storage.save()`.
   - `disk` is what physically resides on stable storage—which may diverge from `durable` during an in-flight or failed `save()` (e.g., if `rename` succeeded before `dirFh.sync()` threw `EIO`, or on a crash between `save()` resolving and `confirmPersist()`).
3. **Committed State (`commitIndex`, `L[0..commitIndex]`):** The prefix known to be committed (`durable.snapshotIndex <= commitIndex <= |L|`), agreeing with the cluster's global committed log history.
4. **Successfully Applied State (`lastApplied`, `applyStatus`, `appState`):** The prefix whose effects have actually been restored/applied to `StateMachine` (`0 <= lastApplied <= commitIndex`), with an explicit `applyStatus: "synced" | "restore_pending"` distinction:
   - **`"synced"` (`durable.snapshotIndex <= lastApplied <= commitIndex`):** `appState` matches the committed prefix through `lastApplied` and advances strictly one index at a time.
   - **`"restore_pending"` (`lastApplied < durable.snapshotIndex`):** immediately after `InstallSnapshot` persists (or on restart from a WAL with `snapshotIndex > 0`) before `StateMachine.restore()` succeeds; log entry application and compaction are blocked until `confirmSnapshotRestored()` advances `lastApplied := durable.snapshotIndex` and returns to `"synced"`.

Rather than pulling async I/O, `node:fs`, `node:http`, or liveness heuristics (Pre-Vote, CheckQuorum, timers) into Dafny, we add **three minimal, composable abstractions** built on this four-way separation and connect them to an integrated Quint/MBT layer with explicit negative controls:

1. **Semantic Log Entries & Validated Unique Configurations** (`LogEntry = { term, payload: EntryPayload }`, `hasValidMembers`).
2. **Index-Preserving, Boundary-Exact Recovery Equivalence** (distinguishing `clusterGenesisCfg` from joiner non-voting status, preserving absolute command indices, and binding snapshot contents to the exact compaction boundary).
3. **Three-Stage Effect Lifecycle (`DurabilityGate`)** (strictly separating pre-transition admission, post-persistence release with ambiguous-disk modeling, and sequential apply/restore/proposal completion).

---

## 2. Diagnosis of the Current Verification Boundary

### What Is Currently Inside vs. Outside the Boundary

| Layer | Currently Verified / Checked | Currently Unverified / Blind Spots |
|---|---|---|
| **Dafny (`src/raft.ts` + `src/raft.dfy`)** | Unbounded quorum intersection, log term matching (`mergeLog`), Figure 8 & joint commit index guards, offset-translated index arithmetic (`compactLogSuffix`, `installSnapshotSuffix`), `nextIndexOnReject`. | `LogEntry` has only `{ term, command: string }`—no entry `kind`, no structured `ClusterConfig`, no member-uniqueness check, no index-preserving command projection, no snapshot-boundary correspondence check, no non-empty snapshot-config guard, and no durability gate. |
| **Quint (`specs/raft.qnt`, `raft_snapshot.qnt`, `raft_membership.qnt`)** | Three **separate** specs: §5 core, §7 snapshots, §6 membership (swap + 3→5 expansion). | Siloed by section: compaction × membership (`5ec5c63` #2) was never explored together; persistence failures and ambiguous disk outcomes are unmodeled; applied state and duplicate replay are unmodeled; `raft.qnt` picks arbitrary `prevIdx` instead of tracking `nextIndex`. |
| **MBT (`test/mbt-node.ts`)** | Replays `specs/raft.qnt` (§5 only) against 3 `RaftNode` + `MemoryStorage` instances; checks `nodes`, `rvReqs`, `rvResps`, `aeResps`, and emitted `AppendEntriesReq` payloads. | Replays §5 only—never exercises snapshots, membership changes, election no-ops, persistence failures, `StateMachine` application, or recovery after restart; still reconstructs `deliverAppendEntries` inputs from Quint; lacks automated negative controls proving the harness catches injected regressions. |
| **Runtime (`src/node.ts`, `src/server.ts`, `src/storage.ts`, `src/kv.ts`)** | Covered by 33 unit/integration tests and `demo:cluster`. | `RaftNode` mutates in-memory durable fields *eagerly before* `storage.save()` completes; fail-closed persistence lives only in `RaftServer`; config scanning lives outside `src/raft.ts`; `KVStateMachine` lacks an independent reference-model conformance suite. |

---

## 3. Proposed Abstractions & Invariants

All new verified abstractions stay pure, small, and **empirically confirmed compatible with current LemmaScript + `lemmascript-quint`** (no `undefined`/`null` unions, no unlowerable recursive calls inside emitted Quint contracts, no toolchain fork required).

### 3.1 Semantic Log Entries & Unique Voting Configurations

Upgrade `LogEntry` in `src/raft.ts` to keep `term` top-level while making entry meaning a 3-variant discriminated union:

```ts
export interface ClusterConfig {
  oldMembers: string[];
  newMembers: string[];
  inJoint: boolean;
}

export type EntryPayload =
  | { tag: "command"; command: string }
  | { tag: "config"; oldMembers: string[]; newMembers: string[]; inJoint: boolean }
  | { tag: "noop" };

export interface LogEntry {
  term: number;
  payload: EntryPayload;
}
```

**Voting Configuration Validity (Non-Empty, Non-Blank, Pairwise Distinct):**
Non-empty arrays alone allow duplicate voters (`["s1", "s1", "s2"]`), letting one node be counted twice in quorum tallies. Enforce uniqueness directly in `src/raft.ts` via pure recursive functions with definitional postconditions:

```ts
// Proved in Dafny (0 errors) AND emitted cleanly as `pure def` in Quint:
export function hasValidMembers(members: string[]): boolean
// members.length >= 1
// && forall(i, 0 <= i && i < members.length ==> members[i] !== "")
// && forall(i, 0 <= i && i < members.length ==>
//      forall(j, i < j && j < members.length ==> members[i] !== members[j]))

export function isValidVotingConfig(cfg: ClusterConfig): boolean
// hasValidMembers(cfg.oldMembers) && (!cfg.inJoint || hasValidMembers(cfg.newMembers))

export function isValidConfigPayload(p: EntryPayload): boolean
// p.tag === "config" && hasValidMembers(p.oldMembers) && (!p.inJoint || hasValidMembers(p.newMembers))
```

**Why `{ term, payload: EntryPayload }` + strict codecs?**
- Every existing term helper (`lastLogTerm`, `termAt`, `prevLogMatches`, `findFirstConflict`, `canCommitIndex`, `snapTermAt`, `installSnapshotSuffix`) still accesses `entry.term` directly with zero tag-projection noise.
- Illegal states are unrepresentable: `"command"` cannot carry a config, `"config"` carries structured membership arrays (removing `"__raft_cfg__:"` string encoding and `JSON.parse` inside consensus logic), and `"noop"` carries no payload (removing `"__raft_noop__"`).
- `mergeLog`, `compactLogSuffix`, `installSnapshotSuffix`, and `logsAgreeUpTo` automatically upgrade to preserve/compare full structural `LogEntry` (`term` + `payload`).
- Strict boundary codecs (`src/codec.ts`, `WAL_FORMAT_VERSION = 3`, `RPC_PROTOCOL_VERSION = 2`) reject unversioned, untagged, malformed, or duplicate-member WALs and RPCs fail-closed before they reach `RaftNode`.

---

### 3.2 Recovery Equivalence (Four-State Model, Genesis vs. Joiner, Verified Quint Lowering)

#### Toolchain-Verified Config Lookup (Resolving `lemmascript-quint` Lowering)

Current `lemmascript-quint` rejects emitted contracts that reference recursive functions lacking a built-in fold lowering (such as `effectiveConfig` or `takePrefix`). Instead of calling `effectiveConfig(snapshotConfig, takePrefix(...))` inside `canCompactLog`, express rightmost config lookup as a **bounded-integer contract oracle** (the same pattern `lemmascript-quint` already uses for `findQuorumOverlap`):

```ts
//@ inline-ensures
export function lastConfigOffsetInPrefix(log: LogEntry[], count: number): number
// requires 0 <= count && count <= log.length
// ensures \result === -1 || (0 <= \result && \result < count)
// ensures \result >= 0 ==> log[\result].payload.tag === "config"
// ensures \result >= 0 ==> forall(j, \result < j && j < count ==> log[j].payload.tag !== "config")
// ensures \result === -1 ==> forall(j, 0 <= j && j < count ==> log[j].payload.tag !== "config")

export function hasValidConfigAfterPrefix(
  snapshotConfig: ClusterConfig,
  log: LogEntry[],
  count: number,
): boolean
// requires 0 <= count && count <= log.length
// ensures \result === (lastConfigOffsetInPrefix(log, count) < 0
//   ? isValidVotingConfig(snapshotConfig)
//   : isValidConfigPayload(log[lastConfigOffsetInPrefix(log, count)].payload))
```

*(Empirically verified against current LemmaScript + `lemmascript-quint`: `lsc gen` + `dafny verify` discharges 17/17 VCs with 0 errors, and `lemmascript-quint check` emits `lastConfigOffsetInPrefix_valid`, deterministic selector `lastConfigOffsetInPrefix`, `hasValidConfigAfterPrefix`, and `canCompactLog_valid` and passes `quint typecheck` cleanly with zero changes to `lemmascript-quint`.)*

In `proofs/raft_recovery.dfy` (companion Dafny proof file registered in `lemmascript.json`), we define the left-fold `FoldConfig(base, log)` and prove `lastConfigOffsetInPrefix` / `EffectiveConfig` agrees with `FoldConfig` for all prefixes (giving the concatenation homomorphism for free without requiring `lemmascript-quint` to lower `FoldConfig`).

#### Upgraded Pre-Transition Compaction & Snapshot Admission Guards

```ts
export function canCompactLog(
  snapshotIndex: number,
  commitIndex: number,
  lastApplied: number,
  snapshotAppliedIndex: number,
  snapshotConfig: ClusterConfig,
  log: LogEntry[],
  compactTo: number,
): boolean
// requires snapshotIndex >= 0 && commitIndex >= snapshotIndex && commitIndex <= snapshotIndex + log.length
// requires 0 <= lastApplied && lastApplied <= commitIndex && snapshotAppliedIndex >= 0
// ensures \result === (
//   compactTo > snapshotIndex
//   && compactTo <= commitIndex
//   && compactTo <= lastApplied
//   && compactTo === snapshotAppliedIndex
//   && hasValidConfigAfterPrefix(snapshotConfig, log, compactTo - snapshotIndex)
// )

export function canAcceptSnapshot(
  currentTerm: number,
  reqTerm: number,
  snapshotIndex: number,
  commitIndex: number,
  lastIncludedIndex: number,
  reqConfig: ClusterConfig,
): boolean
// ensures \result === (
//   reqTerm >= currentTerm
//   && lastIncludedIndex > snapshotIndex
//   && lastIncludedIndex > commitIndex
//   && isValidVotingConfig(reqConfig)
// )
```

**Why `compactTo === snapshotAppliedIndex` is required:**
If a state machine has applied index 2 (`count = 2`), calling `compact(compactTo = 1, stateMachine.snapshot())` passes `compactTo <= lastApplied` and every codec law, yet writes a snapshot of index 2 at boundary 1—so recovery restores `2` and replays entry 2 to get `3`! Requiring `compactTo === snapshotAppliedIndex` (equal to `lastApplied` for a live single-snapshot `StateMachine`, or the exact index captured by a point-in-time historical snapshot) binds snapshot contents to the exact compaction boundary.

#### Index-Preserving Command Projection & Abstract State Machine

Because `StateMachine.apply(command, index)` receives the absolute 1-based log index (e.g., `KVStateMachine` stores `lastAppliedIndex`), `[Command("A")]` and `[NoOp, Command("A")]` are **observationally distinct**. Preserve indices explicitly:

```ts
export interface IndexedCommand {
  index: number;   // 1-based absolute logical Raft index
  command: string;
}
```

In `proofs/raft_recovery.dfy` (and mirrored as a `foldl` in `specs/raft_integrated.qnt`, since no emitted `raft.contracts.qnt` oracle calls it):
- `ExtractIndexedCommands(entries: seq<LogEntry>, startIndex: int): seq<IndexedCommand>` maps `entries[i]` with `payload == Command(c)` to `IndexedCommand(startIndex + i, c)` and drops `Config`/`NoOp`.
- Abstract state machine `(AppState, InitState, ApplyCmd(s, ic), ApplyAll(s, ics), Encode(s), Decode(d))` with two explicit hypotheses (discharged empirically per concrete `StateMachine`):
  1. **Codec Round-Trip Law:** $\forall s \in \text{ReachableAppState}.\ \text{Decode}(\text{Encode}(s)) \equiv s$.
  2. **Clean Initialization / Reset Law:** Fresh construction starts at `InitState`; in-place restart with `snapshotIndex == 0` invokes `reset()` or `Decode(Encode(InitState))`, both yielding `InitState`.

#### Exact Representation Invariant (Full Logical Log + Cluster Genesis vs. Local Bootstrap)

Distinguish the cluster's immutable genesis voting configuration **`clusterGenesisCfg`** (`isValidVotingConfig(clusterGenesisCfg)`) from each node's immutable **`localBootstrapCfg`**:
- **Original voter:** `localBootstrapCfg = clusterGenesisCfg`.
- **Joining node (`join: true`):** `localBootstrapCfg = EMPTY_CONFIG` (`oldMembers: [], newMembers: [], inJoint: false`).

A node's physical state `phys = (snapshotIndex, snapshotTerm, snapshotData, snapshotConfig, logSuffix)` accurately represents its **full logical log `L`** (including uncommitted entries!) under `(clusterGenesisCfg, localBootstrapCfg)` — written `RepresentsLogicalLog(phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg)` — iff:

1. **Index & suffix bounds:** `0 <= phys.snapshotIndex <= commitIndex <= |L|` and `phys.logSuffix == L[phys.snapshotIndex .. |L|]`.
2. **Snapshot boundary term:** `phys.snapshotIndex == 0 ==> phys.snapshotTerm == 0` and `phys.snapshotIndex > 0 ==> phys.snapshotTerm == L[phys.snapshotIndex - 1].term`.
3. **Snapshot application content:**
   - `phys.snapshotIndex == 0 ==> phys.snapshotData == ""` *(fresh empty storage never invokes `Decode("")`)*.
   - `phys.snapshotIndex > 0 ==> Decode(phys.snapshotData) == ApplyAll(InitState, ExtractIndexedCommands(L[0 .. phys.snapshotIndex], 1))`.
4. **Membership representation (pinning uncompacted bootstrap & distinguishing genesis from unconfigured joiner):**
   - **Uncompacted bootstrap pinning:** `phys.snapshotIndex == 0 ==> phys.snapshotConfig == localBootstrapCfg`. *(Prevents a later `Config` entry in `logSuffix` from masking a corrupt initial `snapshotConfig` when compacting an earlier prefix!)*
   - Let `configured(phys) := isValidVotingConfig(phys.snapshotConfig) || lastConfigOffsetInPrefix(phys.logSuffix, |phys.logSuffix|) >= 0`.
   - If `phys.snapshotIndex > 0`: `isValidVotingConfig(phys.snapshotConfig)` **and** `phys.snapshotConfig == FoldConfig(clusterGenesisCfg, L[0 .. phys.snapshotIndex])`. *(Handles `S4` receiving a snapshot at index 1 containing only `[NoOp]` with `snapshotConfig == clusterGenesisCfg`!)*
   - If `!configured(phys)`: `phys.snapshotIndex == 0` **and** `EffectiveConfig(phys.snapshotConfig, phys.logSuffix) == EMPTY_CONFIG` *(unconfigured joiner: non-voting, cannot start elections, cannot compact!)*.
   - If `configured(phys)`: `EffectiveConfig(phys.snapshotConfig, phys.logSuffix) == FoldConfig(clusterGenesisCfg, L)` *(tracks the full logical log `L`, including any uncommitted `Config` entry in `phys.logSuffix`!)*.

And a node's volatile applied state `(lastApplied, applyStatus, appState)` satisfies `AppliedMatchesLog(phys, L, commitIndex, lastApplied, applyStatus, appState)` iff:
- `0 <= lastApplied <= commitIndex <= |L|` and `applyStatus == (if lastApplied < phys.snapshotIndex then "restore_pending" else "synced")`;
- When `applyStatus == "synced"` (`phys.snapshotIndex <= lastApplied`): `appState == ApplyAll(InitState, ExtractIndexedCommands(L[0 .. lastApplied], 1))`;
- When `applyStatus == "restore_pending"` (`lastApplied < phys.snapshotIndex`): `appState` is awaiting restoration from `phys.snapshotData`, so entry application and compaction are disabled until `confirmSnapshotRestored(phys.snapshotIndex)` succeeds.

Recovered observable state at any committed target `c` (`phys.snapshotIndex <= c <= commitIndex`) is:

```
RecoverState(phys, c) =
  let base = if phys.snapshotIndex > 0 then Decode(phys.snapshotData) else InitState
  ApplyAll(base, ExtractIndexedCommands(phys.logSuffix[0 .. c - phys.snapshotIndex], phys.snapshotIndex + 1))
```

---

### 3.3 Three-Stage Effect Lifecycle (`DurabilityGate`) & Ambiguous Disk Model

To avoid conflating pre-transition checks with post-persistence state—and to support multi-entry apply batches like `[NoOp@1, A@2, B@3]` and ambiguous disk failures cleanly—split every transition into **three distinct stages**:

```ts
export interface DurableState {
  currentTerm: number;
  votedFor: string;
  snapshotIndex: number;
  snapshotTerm: number;
  snapshotData: string;
  snapshotConfig: ClusterConfig;
  log: LogEntry[];
}

export type GatePhase = "ready" | "awaiting_persist" | "halted";
```

#### Stage 1 — Pre-Transition Admission (on `(preDurable, preVolatile)` while `phase === "ready"`)

Evaluates whether a requested transition is legal **before** mutating `durable` or `lastApplied`:
- Election / vote grant (`canGrantVote`), replication (`canAcceptAppend` / `snapPrevLogMatches`), commit advancement (`canCommitIndex` / `canCommitJointIndex` / `advanceFollowerCommit`), config change (`canStartConfigChange`), compaction (`canCompactLog` including `compactTo === snapshotAppliedIndex`), and snapshot install (`canAcceptSnapshot`).
- Branches cleanly on whether durable state changes:
  - **No durable mutation (`durableEquals(preDurable, nextDurable)`):** stays in `phase === "ready"` and takes **Stage 2A (Immediate Release)** below.
  - **Durable mutation (`!durableEquals(preDurable, nextDurable)`):** records `pending = { preDurable, nextDurable, nextCommitIndex, deferredMessages, originatingEvidence }` and transitions `phase: "ready" -> "awaiting_persist"` for **Stage 2B (Persisted Release)**. **Zero effects are released.** Any new transition while `awaiting_persist` is rejected.

#### Stage 2 — Effect Release (Two Parallel Paths Sharing the Same Confirmed-`durable` Guards)

- **Path 2A — Immediate Release (`durableEquals(preDurable, nextDurable)`, `phase === "ready"`):**
  - Covers transitions that need no disk write—such as a same-term heartbeat advancing `commitIndex` from `1` to `2`, updating leader `matchIndex`/`nextIndex`, or acknowledging an already-persisted prefix.
  - Never enters `awaiting_persist` and never calls `confirmPersist()`.
  - Updates volatile state (`commitIndex := max(commitIndex, nextCommitIndex)`), immediately releases outbound RPCs (validated against the unchanged confirmed `durable` state using the table below), and exposes newly committed entries (`lastApplied < commitIndex`) for Stage 3.

- **Path 2B — Persisted Release (`!durableEquals(preDurable, nextDurable)`, `phase === "awaiting_persist"`):**
  1. **On `storage.save(nextDurable)` success → `confirmPersist()`:**
     - Requires `phase === "awaiting_persist"`.
     - Atomically commits `durable := pending.nextDurable`, `commitIndex := max(commitIndex, pending.nextCommitIndex)`, `pending := null`, `phase := "ready"`.
     - If `durable.snapshotIndex > lastApplied` (e.g., `InstallSnapshot`), `applyStatus` becomes `"restore_pending"` until Stage 3 restores the snapshot.
     - Releases `pending.deferredMessages`—every outbound acknowledgment satisfies its **post-persistence** authorization predicate against confirmed `durable` **and** its originating request:

| Outbound RPC | Post-Persistence Authorization Predicate (`phase === "ready"`, evaluated against confirmed `durable`) |
|---|---|
| **`RequestVoteResp(term, to, granted)`** | `term === durable.currentTerm` and (`granted ==> durable.votedFor === to`). |
| **`AppendEntriesResp(term, success, matchIdx)`** *(for originating `req: AppendEntriesReq`)* | `term === durable.currentTerm`; and if `success`: (a) when `req.prevLogIdx + req.entries.length <= durable.snapshotIndex`, `matchIdx === durable.snapshotIndex`; (b) otherwise, `matchIdx === req.prevLogIdx + req.entries.length <= snapLastLogIndex(durable.snapshotIndex, durable.log)`, boundary agrees with `durable` (`snapPrevLogMatches` if `req.prevLogIdx >= durable.snapshotIndex`, else `req.entries[durable.snapshotIndex - req.prevLogIdx - 1].term === durable.snapshotTerm`), **and every entry of `req.entries` at logical index `i > durable.snapshotIndex` equals `durable.log[i - durable.snapshotIndex - 1]` verbatim (`term` + `EntryPayload`)**. |
| **`InstallSnapshotResp(term, success, matchIdx)`** *(for originating `req: InstallSnapshotReq`)* | `term === durable.currentTerm`; and if `success`: `isValidVotingConfig(req.config)` and **either** *(installed)* `durable.snapshotIndex >= req.lastIncludedIndex && matchIdx === durable.snapshotIndex && isValidVotingConfig(durable.snapshotConfig)`, **or** *(already durably covered by committed log/snapshot)* `req.lastIncludedIndex <= commitIndex && matchIdx === max(durable.snapshotIndex, commitIndex) && matchIdx <= snapLastLogIndex(durable.snapshotIndex, durable.log)`. |

     - **Note:** Neither Path 2A nor `confirmPersist()` advances `lastApplied`; both only expose pending restore/apply work for Stage 3.

  2. **On `storage.save()` error → `failPersist()` (and Ambiguous Disk Outcomes):**
     - Transitions `pending := null`, `phase := "halted"`. Releases **zero** effects; all future transitions while `"halted"` return zero effects and leave `durable` untouched.
     - **Ambiguous disk modeling:** Because a failure such as `dirFh.sync()` `EIO` can happen *after* atomic `rename(tmp, wal)`—and a process can crash between `save()` finishing and `confirmPersist()` running—the physical `disk` state after `failPersist()` or a crash during `awaiting_persist` is **nondeterministically either `preDurable` or `nextDurable`**.
     - Safety holds under **both** recovery outcomes because `nextDurable` was already admitted by Stage 1 Raft guards and zero effects were released before `confirmPersist()`.

#### Stage 3 — Sequential Completion (Restore, Apply One-by-One, Fail-Closed Apply Errors, Client Proposal Ack)

Separating Stage 3 from Stage 2 makes batch application (`[NoOp@1, A@2, B@3]`), snapshot restoration, and application failure completely sound:

1. **Snapshot restoration (`applyStatus === "restore_pending"`, i.e., `durable.snapshotIndex > lastApplied`):**
   - While `phase === "ready" && applyStatus === "restore_pending"`, `nextEntryToApply()` returns none and `canCompactLog` returns `false`.
   - Shell calls `stateMachine.restore(durable.snapshotData)` → on success calls `confirmSnapshotRestored(durable.snapshotIndex)`, which checks `idx === durable.snapshotIndex && idx > lastApplied`, sets `lastApplied := durable.snapshotIndex`, transitions `applyStatus := "synced"`, and fails any superseded pending proposals with `index <= durable.snapshotIndex`.
2. **Sequential entry application (`applyStatus === "synced"` and `lastApplied < commitIndex`):**
   - `nextEntryToApply()` yields `{ index: lastApplied + 1, entry: durable.log[lastApplied - durable.snapshotIndex] }` iff `phase === "ready" && applyStatus === "synced"`.
   - For `entry.payload.tag === "command"`: shell invokes `result = stateMachine.apply(entry.payload.command, index)`, then calls `confirmApplied(index)` which checks `index === lastApplied + 1 && index <= commitIndex` and advances `lastApplied := index`.
   - For `entry.payload.tag === "config" | "noop"`: shell does **not** invoke `stateMachine.apply()`, and calls `confirmApplied(index)` directly.
3. **Fail-closed partial application failure (`failApply()`):**
   - Because an arbitrary `StateMachine.apply()` or `restore()` can mutate internal state partway through before throwing, merely withholding `confirmApplied()` would leave `appState` silently dirty.
   - Therefore, any exception thrown by `stateMachine.apply()` or `stateMachine.restore()` invokes **`failApply()`**, which latches **`phase := "halted"`** (blocking all further RPCs, applies, compactions, proposals, **and direct local state-machine reads** so dirty application state is never exposed). Resuming operation requires full recovery—reconstructing a clean `StateMachine` from `durable` (`restore(durable.snapshotData)` if `snapshotIndex > 0`, or `reset()`/`initialSnapshot` if `snapshotIndex === 0`) and replaying **only the re-established committed prefix** (never uncommitted tail entries in `durable.log`).
4. **Client proposal completion:**
   - Pending proposals are tied explicitly to Stage 3 `applyNext`: a pending proposal `(index, term, command)` resolves `{ ok: true, result }` **only during** `confirmApplied(index)` (requiring `phase === "ready" && applyStatus === "synced" && index === lastApplied + 1 <= commitIndex`) for an entry at `index` with `entry.term === term && entry.payload === Command(command)`. If an entry at `index` has `entry.term !== term`, or `confirmSnapshotRestored` jumps past `index`, the proposal resolves `{ ok: false }`.

---

## 4. Boundary Shift: What Moves Into the Verified Kernel vs. What Stays Out

| Responsibility | Current Location | Proposed Location |
|---|---|---|
| Entry type (`Command` / `Config` / `NoOp`), structured `ClusterConfig`, unique member validation (`hasValidMembers`) | Unverified `src/node.ts` + `src/storage-memory.ts` | **Verified `src/raft.ts`** (first-class ADT + pure Dafny/Quint predicates) |
| Config prefix lookup (`lastConfigOffsetInPrefix`, `hasValidConfigAfterPrefix`) & `canCompactLog` / `canAcceptSnapshot` | Unverified loops & ad-hoc checks in `src/node.ts` | **Verified `src/raft.ts`** (including `compactTo === snapshotAppliedIndex` and `isValidVotingConfig`) |
| Three-stage `DurabilityGate` (`ready` / `awaiting_persist` / `halted`), post-persistence RPC authorization, and sequential `confirmApplied` / `confirmSnapshotRestored` guards | Eager mutation in `src/node.ts` + ad-hoc error handling in `src/server.ts` | **Verified `src/raft.ts`** (pure gate transitions & authorization predicates) enforced structurally by `RaftNode` |
| Unbounded recovery equivalence (full logical log `L`, index-preserving commands, genesis vs. joiner membership, compaction/restart/install) | Unproved | **Verified `proofs/raft_recovery.dfy`** + **Quint `specs/raft_integrated.qnt`** + **independent `KVRefModel`** |
| Versioned wire & WAL JSON decoding (`formatVersion = 3`, `protocolVersion = 2`) | `src/storage-memory.ts` + `src/node.ts` | **Typed boundary codec (`src/codec.ts`)** — strict fail-closed parsing + unit/negative tests |
| Async `Promise` queue, timers, `FileStorage` (`node:fs` `fsync`/`rename`), `HttpTransport` (`node:http`) | `src/server.ts`, `src/storage.ts`, `src/transport.ts` | **Stays outside verified kernel** — thin I/O shell + failure-injection tests (`EIO`, `SIGKILL`, `demo:cluster`) |
| Liveness heuristics (randomized timers, `nextIndex` hints, Pre-Vote §9.6, CheckQuorum, removed-peer catch-up) & React UI | `src/node.ts`, `src/App.tsx`, `src/LiveClusterDemo.tsx` | **Stays outside safety kernel** — unit/integration tested |

---

## 5. Concrete Theorems, Quint Invariants, and Runtime Conformance Checks

### 5.1 Unbounded Dafny Theorems (`src/raft.ts` + `proofs/raft_recovery.dfy`)

All existing 107 VCs remain (upgraded to structured `LogEntry`). We add **8 focused theorems** (0 axioms):

1. **`mergeLog_preserves_semantic_entries`** *(upgraded automatically from `mergeLog_ensures`)*: `mergeLog` preserves exact `LogEntry` (`term` + `EntryPayload`) on the matched prefix and installs exact `LogEntry` on the divergent suffix; reordered matching RPCs return `L` identically.
2. **`extractIndexedCommands_concat` (Shifted Command Homomorphism):**
   `ExtractIndexedCommands(concatLogs(a, b), start) == ExtractIndexedCommands(a, start) + ExtractIndexedCommands(b, start + |a|)`.
3. **`effectiveConfig_matches_fold` & `effectiveConfig_concat`:**
   `lastConfigOffsetInPrefix` / `EffectiveConfig` agrees with the left-fold `FoldConfig`, yielding `FoldConfig(base, concatLogs(a, b)) == FoldConfig(FoldConfig(base, a), b)` and `hasValidConfigAfterPrefix(snapCfg, log, count) == isValidVotingConfig(FoldConfig(snapCfg, log[..count]))`.
4. **`compaction_preserves_recovery_equivalence`:**
   Assuming `RepresentsLogicalLog(phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg)` (which pins `phys.snapshotConfig == localBootstrapCfg` when `snapshotIndex == 0`), `AppliedMatchesLog(..., lastApplied, "synced", appState)`, `canCompactLog(..., snapshotAppliedIndex, ..., compactTo)` (so `compactTo == snapshotAppliedIndex`), and **exact boundary snapshot correspondence** `Decode(snapshotData) == ApplyAll(InitState, ExtractIndexedCommands(L[0..compactTo], 1))` (discharged automatically when `snapshotData == Encode(appState)` and `compactTo == lastApplied` under the Codec Round-Trip Law), compacting `phys` to `compactTo` yields `phys'` such that:
   - `RepresentsLogicalLog(phys', L, commitIndex, clusterGenesisCfg, localBootstrapCfg)`,
   - `RecoverState(phys', c) == RecoverState(phys, c)` for all `compactTo <= c <= commitIndex`,
   - `EffectiveConfig(phys'.snapshotConfig, phys'.logSuffix) == EffectiveConfig(phys.snapshotConfig, phys.logSuffix)`, and
   - `isValidVotingConfig(phys'.snapshotConfig)`.
5. **`restart_preserves_recovery_equivalence`:**
   Assuming `RepresentsLogicalLog(phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg)` and the Reset + Codec Round-Trip Laws, restarting from `phys` (entering `restore_pending` when `phys.snapshotIndex > 0` and calling `confirmSnapshotRestored(phys.snapshotIndex)` after restoring `Decode(phys.snapshotData)`, or resetting to `InitState` in `synced` mode at `lastApplied = 0` when `phys.snapshotIndex == 0`) and sequentially applying `phys.logSuffix[0 .. c - phys.snapshotIndex]` yields `ApplyAll(InitState, ExtractIndexedCommands(L[0..c], 1))` for all `phys.snapshotIndex <= c <= commitIndex`, and recovers `EffectiveConfig` identically.
6. **`installSnapshot_preserves_recovery_equivalence`:**
   Separates the **installed committed prefix `G[0..lastIncludedIndex]`** from any **retained uncommitted local tail `T = installSnapshotSuffix(...)`**:
   - Assume an incoming snapshot `(lastIncludedIndex, lastIncludedTerm, snapData, snapConfig)` satisfies `canAcceptSnapshot` (hence `lastIncludedIndex > commitIndex`) and represents committed prefix `G[0..lastIncludedIndex]` with exact boundary term `lastIncludedTerm == G[lastIncludedIndex - 1].term`, `snapConfig == FoldConfig(clusterGenesisCfg, G[0..lastIncludedIndex])`, and `Decode(snapData) == ApplyAll(InitState, ExtractIndexedCommands(G[0..lastIncludedIndex], 1))`.
   - Define the post-install logical log as `L' = G[0..lastIncludedIndex] ++ T`, where `T = L[lastIncludedIndex..]` if `lastIncludedIndex <= |L| && L[lastIncludedIndex - 1].term == lastIncludedTerm` (§7 Step 6) and `T = []` otherwise, with `commitIndex' = lastIncludedIndex` (so **every entry in `T` is strictly uncommitted** and need not agree with future leader commits!).
   - Installing the snapshot produces `phys'` (with `applyStatus = "restore_pending"` until `confirmSnapshotRestored(lastIncludedIndex)` runs) such that:
     - `RepresentsLogicalLog(phys', L', lastIncludedIndex, clusterGenesisCfg, localBootstrapCfg)` holds unconditionally (including for an unconfigured joiner with `localBootstrapCfg == EMPTY_CONFIG`);
     - **Committed-prefix recovery equivalence:** `RecoverState(phys', lastIncludedIndex) == ApplyAll(InitState, ExtractIndexedCommands(G[0..lastIncludedIndex], 1))`;
     - **Retained-tail semantics:** `EffectiveConfig(phys'.snapshotConfig, T) == FoldConfig(clusterGenesisCfg, L')`; if subsequent commits include a prefix of `T`, `RecoverState(phys', c)` matches `L'[0..c]`, whereas if a later leader sends conflicting entries for indices `> lastIncludedIndex`, `mergeLog` safely replaces the divergent uncommitted tail `T`.
7. **`durabilityGate_effect_soundness`:**
   Under Stage 1–3 transitions (both Path 2A immediate release and Path 2B persisted release): `awaiting_persist` and `halted` emit zero effects; `halted` (entered via `failPersist()` or `failApply()`) is absorbing until recovery; every released RPC satisfies its post-persistence authorization predicate against confirmed `durable` (and originating request); while `applyStatus == "restore_pending"`, entry application and compaction are blocked until `confirmSnapshotRestored(durable.snapshotIndex)` establishes `"synced"`; in `"synced"`, `lastApplied` advances strictly by `+1` on `confirmApplied`, never exceeding `commitIndex`.
8. **`ambiguous_persist_recovery_safety`:**
   If `preDurable` and `nextDurable` both satisfy `RepresentsLogicalLog` (admitted by Stage 1) and a failure or crash occurs during `awaiting_persist` with zero released effects, recovering from *either* `disk == preDurable` or `disk == nextDurable` preserves `RepresentsLogicalLog` and `RecoveryEquivalence`.

### 5.2 Integrated Quint Specification (`specs/raft_integrated.qnt`)

Keep `specs/raft.qnt`, `specs/raft_snapshot.qnt`, and `specs/raft_membership.qnt` (upgraded to `EntryPayload` + `hasValidConfigAfterPrefix`) for fast targeted contract mutation (`scripts/mutate.mjs`), and add **one compact integrated spec** `specs/raft_integrated.qnt`:

- **Tight bounds:** 4 nodes (`C_old = {s1, s2, s3}` with `localBootstrapCfg = clusterGenesisCfg`, non-voting joiner `s4` with `localBootstrapCfg = EMPTY_CONFIG`, reconfiguring `C_old → (C_old, {s2, s3, s4}) → {s2, s3, s4}`), `MAX_TERM = 3`, `MAX_LOG = 5`, two non-idempotent commands (`"A"`, `"B"`), plus `Config` and `NoOp` entries.
- **Per-node state:** `disk: DurableState`, `durable: DurableState`, `pending: PendingOp`, `gatePhase: GatePhase`, `applyStatus: str` (`"synced" | "restore_pending"`), `role`, `commitIndex`, `lastApplied`, `nextIndex`, `matchIndex`, `appliedHistory: List[IndexedCommand]` (index-preserving!).
- **Actions:** `timeout`, `persistOk`, `persistFail(diskWroteNew: bool)` (modeling both pre-rename failure and post-rename `dirFh.sync()` `EIO`!), `crashBeforeConfirm(diskWroteNew: bool)`, `crashAndRecover` (reloads strictly from `disk`, entering `"restore_pending"` if `disk.snapshotIndex > 0` else `"synced"` at `lastApplied = 0`!), `deliverRVReq`/`Resp`, `proposeCmd`, `proposeConfig`, `sendReplication` (strictly driven by `nextIndex[peer]`, choosing `InstallSnapshotReq` vs. `AppendEntriesReq`), `deliverAEReq`/`Resp` (including Path 2A immediate commit-advancing heartbeats with no persistence!), `deliverSnapReq`/`Resp`, `applyNext` (Stage 3 step-by-step in `"synced"`), `restoreSnapshot` (Stage 3 `"restore_pending" -> "synced"`), `failApply` (Stage 3 fail-closed halt), `compact` (Stage 1 at `compactTo == lastApplied` in `"synced"`).
- **Global Invariants:**
  1. **`CoreRaftSafetyInv`:** `ElectionSafetyInv`, `LogMatchingInv` (full `EntryPayload`), `LeaderCompletenessInv`, `StateMachineSafetyInv`.
  2. **`EffectAuthorizationInv`:** Every RPC in all 6 network bags satisfies its Stage 2 authorization predicate against the sender's confirmed `durable` state at emission (including exact suffix agreement for `AppendEntriesResp` and both installed & already-committed branches for `InstallSnapshotResp`); `halted` / `awaiting_persist` nodes emit zero effects.
  3. **`RecoveryEquivalenceInv`:**
     - `0 <= n.lastApplied <= n.commitIndex <= logicalLen(n.durable)` and `n.durable.snapshotIndex <= n.commitIndex`.
     - `n.applyStatus == (if n.lastApplied < n.durable.snapshotIndex then "restore_pending" else "synced")`.
     - Whenever `n.gatePhase != "halted"` and `n.applyStatus == "synced"`: `n.appliedHistory == extractIndexedCommands(globalCommitted[1..n.lastApplied], 1)`.
     - Membership invariant (`snapshotIndex == 0 ==> snapshotConfig == localBootstrapCfg`, plus `clusterGenesisCfg` vs. unconfigured joiner `s4`) holds for both `n.durable` and `n.disk` across full logical logs (including uncommitted `Config` entries).
  4. **`ClientAckDurabilityInv` (tied directly to `applyNext` & pending proposals):**
     - *Acknowledgment-time link:* `proposeCmd` records a pending client proposal `(nodeId, idx, term, cmd)`; `applyNext` on node `n` resolves a matching pending proposal into `ackedClientWrites` only when `n.gatePhase == "ready" && n.applyStatus == "synced"` and `applyNext` applies `{ term, payload: Command(cmd) }` at `idx == n.lastApplied + 1 <= n.commitIndex`.
     - *Persistent global invariant (holds across restarts and crashes):* every historical `(idx, term, cmd)` in `ackedClientWrites` satisfies `idx in globalCommitted.keys() && globalCommitted[idx] == { term, payload: Command(cmd) }`, and every non-halted node `m` in `"synced"` mode with `m.lastApplied >= idx` contains `{ index: idx, command: cmd }` in `m.appliedHistory`.
- **Enforced Non-Vacuity Observations (11):**
  `persistFailKeepOldObs`, `ambiguousPersistRecoverNewObs`, `crashBeforeConfirmObs`, `immediateHeartbeatCommitObs`, `compactAfterApplyObs`, `installSnapshotOnJoinerBeforeConfigObs`, `joinerRefusesEmptyCompactObs`, `reconfigCompleteObs`, `noopRecoversPriorCommitObs`, `batchApplyWithNoOpObs`, `clientAckObs`.

### 5.3 Runtime Conformance Checks & Mandatory Negative Controls

1. **Zero-Reconstruction Integrated MBT (`test/mbt-integrated.ts`):**
   - Replays `specs/raft_integrated.qnt` directly against 4 real `RaftNode` instances + a fault-injectable storage supporting both pre-rename and post-rename `persistFail` + a non-idempotent index-sensitive `HistoryStateMachine` (recording `{ index, command }[]`, strict JSON codec, tested both with and without `reset()`).
   - **Zero synthetic RPC reconstruction:** Every delivered `RVReq`, `RVResp`, `AEReq`, `AEResp`, `SnapReq`, `SnapResp` is pulled verbatim from `RaftNode`'s actual emitted message set.
   - Compares full `durable`, `disk`, `gatePhase`, `applyStatus`, `commitIndex`, `lastApplied`, `activeConfig`, `nextIndex`/`matchIndex`, `appliedHistory`, **actual client proposal completions (`ackedClientWrites`)**, and all 6 RPC bags on every step.
2. **Independent `KVRefModel` & `StateMachine` Contract Harness (`test/state-machine-conformance.test.ts`):**
   - Standalone `KVRefModel` built solely on `Map<string, string>` + `lastAppliedIndex` (zero JSON, zero object-property indexing) replaying raw `IndexedCommand[]` from index 1.
   - Deterministic randomized traces testing `KVStateMachine` over adversarial keys (`"__proto__"`, `"constructor"`, `"toString"`, `"valueOf"`, `"hasOwnProperty"`, `""`, `"\u0000"`, JSON strings) across `set`/`del`/`cas`, compaction at `lastApplied`, `FileStorage` reload, and in-place restart.
   - Reusable `assertStateMachineContract(factory, commands)` helper to discharge the Codec Round-Trip, Index Fidelity, and Reset hypotheses for any custom `StateMachine`.
3. **Mandatory Negative-Control Suite (`test/negative-controls.test.ts`):**
   Eight targeted negative controls—each injecting a concrete historical fault and asserting the corresponding verification layer **fails**:
   - **NC-1a (Malformed/untagged wire or WAL input):** Missing `payload.tag`, unknown tag, duplicate member IDs, or missing `formatVersion`/`protocolVersion` → boundary codec (`src/codec.ts`) and `handleAppendEntriesReq` MUST reject fail-closed.
   - **NC-1b (Well-formed semantic substitution):** Mutate an outgoing `{ tag: "command", command: "A" }` to a syntactically valid `{ tag: "noop" }` in `AppendEntriesReq` → passes decoder, MUST fail integrated MBT sender-history & payload conformance.
   - **NC-2 (Snapshot key loss):** Faulty `KVStateMachine` dropping `"__proto__"` during `snapshot()` → MUST fail independent `KVRefModel` conformance.
   - **NC-3 (Pre-persistence or post-failure effect leak):** Emit `AppendEntriesResp` before `confirmPersist()` or after `failPersist()` → MUST fail `DurabilityGate` checks and integrated MBT.
   - **NC-4 (Missing restart reset / duplicate apply):** Skip reset on in-place restart with `snapshotIndex === 0` → MUST fail non-idempotent `HistoryStateMachine` recovery check.
   - **NC-5a (Empty-config or duplicate-member compaction):** Bypass `hasValidConfigAfterPrefix` on a joiner or duplicate member list → MUST fail verified `canCompactLog` and Quint `RecoveryEquivalenceInv`.
   - **NC-5b (Snapshot-to-index mismatch):** Call `compact(compactTo = 1, snapshotFromIndex2)` when `lastApplied === 2` → MUST fail `canCompactLog` (`compactTo === snapshotAppliedIndex`) and recovery-equivalence check.
   - **NC-6 (Weakened protocol contract):** Existing `verifyMutationReport` negative controls (killed mutant surviving, unexpected error, missing clause) → MUST exit non-zero.

---

## 6. Historical Bug → Verification Layer Mapping

| # | Historical Bug | Revision | Layer Preventing / Catching It Under New Design |
|---|---|---|---|
| 1 | Joiners treated all peers as voters → 3→5 split brain | `dda1ec0` #1, #5 | **Quint `raft_integrated.qnt` + `raft_membership.qnt` + integrated MBT** (joiner starts `EMPTY_CONFIG` while `clusterGenesisCfg` stays immutable). |
| 2 | Failed `storage.save()` left mutated state in memory; retransmitted AE acked undurable entries | `dda1ec0` #2, #7 | **Structurally impossible via `DurabilityGate`** (`durable` unmutated until `confirmPersist()`; `failPersist()` latches `halted`) + **Dafny Theorem 7** + **Quint `persistFail` & `EffectAuthorizationInv`** + **NC-3**. |
| 3 | Stale AE rejection rewound `nextIndex < matchIndex + 1` | `dda1ec0` #3 | **Verified `nextIndexOnReject` + integrated MBT `nextIndex` invariant** (exercised alongside snapshots). |
| 4 | Committed entries unapplied after full-cluster restart | `dda1ec0` #4 | **Quint `raft_integrated.qnt` (`NoOp` on election + `noopRecoversPriorCommitObs`) + integrated MBT `appliedHistory` check**. |
| 5 | Original node restarted with empty storage reconstructed 5-node voter set → split brain | `5ec5c63` #1 | **Immutable `clusterGenesisCfg` / `localBootstrapCfg` in `RepresentsLogicalLog` + Quint `crashAndRecover` + integrated MBT**. |
| 6 | Joiner compacted entries before first config → empty-membership snapshot bricked cluster | `5ec5c63` #2 | **Deductively blocked by verified `canCompactLog` (`hasValidConfigAfterPrefix`) & `canAcceptSnapshot` + Dafny Theorem 4 + Quint `RecoveryEquivalenceInv` + NC-5a**. |
| 7 | Directory `fsync` `EIO` swallowed, acking undurable write | `5ec5c63` #4 | **`FileStorage` error propagation tests** + **`DurabilityGate.failPersist()`** (halting node with zero effects while **Dafny Theorem 8 & Quint `ambiguousPersistRecoverNewObs`** prove recovery is safe even if `rename` landed). |
| 8 | Application commands (`__raft_noop__`, `__raft_cfg__:...`) collided with internal entries | `5ec5c63` #5 | **Structurally impossible via `EntryPayload` ADT** (disjoint constructors; zero magic string prefixes). |
| 9 | Fresh startup called `restore("")`, crashing JSON state machines | `5ec5c63` #6 | **Formalized in `RepresentsLogicalLog` (`snapshotIndex == 0 ==> snapshotData == ""`, never calling `Decode("")`) + `assertStateMachineContract`**. |
| 10 | MBT concealed inverted vote/append responses, empty AE payloads, and `Command`→`NoOp` substitution | `dda1ec0` #6, `5ec5c63` #7, `9cf512a` #4, `6eb2e00` #4 | **Zero-reconstruction `test/mbt-integrated.ts`** (all 6 RPC types pulled verbatim from `RaftNode` emissions, full `EntryPayload` & `appliedHistory` comparison) + **NC-1b**. |
| 11 | Legacy untagged WAL replay caused split brain & data loss | `9cf512a` #1 | **Strict versioned boundary codec (`src/codec.ts`, `formatVersion = 3`)** + **NC-1a**. |
| 12 | In-place restart duplicated custom `StateMachine` effects when `reset()` omitted | `9cf512a` #3 | **Dafny Theorem 5 (Reset Law) + Quint `crashAndRecover` (`appliedHistory: List[IndexedCommand]`) + integrated MBT (`HistoryStateMachine` without `reset()`) + NC-4**. |
| 13 | `KVStateMachine` silently lost `"__proto__"` on snapshot compaction | `6eb2e00` #1 | **Independent `KVRefModel` + `assertStateMachineContract` adversarial key suite + NC-2**. |
| 14 | Mixed-version untagged `AppendEntriesReq` committed config as command on joiners | `6eb2e00` #2 | **Strict RPC boundary codec (`protocolVersion = 2`) + `EntryPayload` validation** + **NC-1a**. |
| 15 | Mutation CI reported results without failing on regressions | `9cf512a` #5 | **Enforced `scripts/mutate.mjs` gate + NC-6** (already implemented). |
| 16 | *(Prevented proactively)* Compacting at index 1 using live snapshot from index 2 → duplicate apply on recovery | Design review #3 | **Verified `canCompactLog` (`compactTo === snapshotAppliedIndex`) + Dafny Theorem 4 + NC-5b**. |
| 17 | *(Prevented proactively)* Duplicate voter IDs inflating quorum counts | Design review #9 | **Verified `hasValidMembers` pairwise-distinct guard + boundary codec + NC-5a**. |

*Explicitly out of scope for the verified safety kernel:* liveness/disruption heuristics (Pre-Vote, CheckQuorum, removed-peer catch-up), async `Promise` queue scheduling, and UI presentation copy.

---

## 7. Remaining Trusted Assumptions & Explicit Limitations

1. **Concrete state-machine & codec laws (`Decode(Encode(s)) == s`, determinism, index fidelity, clean reset, non-throwing valid apply):** Dafny proves recovery equivalence *parameterized over* an abstract `AppState` satisfying these laws. For `KVStateMachine` (and user state machines), they are discharged **empirically** via `KVRefModel` and `assertStateMachineContract`, not proved over V8's `JSON.stringify`/`JSON.parse`. If a faulty `StateMachine.apply()` or `restore()` throws at runtime, `failApply()` halts the node fail-closed (blocking direct local reads as well as protocol effects) so potentially half-mutated state is never exposed until full reconstruction from `durable` and replay of the re-established committed prefix.
2. **Bounded Quint simulation (safety only):** `specs/raft_integrated.qnt` explores finite bounds (4 nodes, `MAX_TERM = 3`, `MAX_LOG = 5`) via randomized simulation. It checks safety, effect authorization, and recovery equivalence—not exhaustive state spaces (unless TLC is later added) and **not liveness** under partial synchrony.
3. **Storage & filesystem semantics (`FileStorage`):** We trust Node.js `fs` and the OS/filesystem to honor `fsync` + atomic `rename` + directory `fsync` when `save()` resolves, and to either preserve `preDurable` or atomically expose `nextDurable` on error/crash (no torn half-written JSON).
4. **Async runtime, caller discipline & network plumbing (`RaftServer`, `HttpTransport`):** Queue serialization, HTTP framing, and timer scheduling stay outside Dafny/Quint and remain empirically tested. (`DurabilityGate` ensures scheduling bugs cannot release unauthorized effects while `awaiting_persist` or `halted`, though it cannot prevent an async queue deadlock.) Additionally, the runtime assumes: (a) callers respect ownership of exposed `RaftNode` references and do not mutate them in place; (b) injected `rng` callbacks are pure and non-reentrant; (c) `StateMachine` methods (`apply`, `snapshot`, `restore`, `reset`) are synchronous; and (d) dirty-read protection applies to guarded `RaftServer.readState()` / `canReadLocalState` reads—external owners holding a direct reference to the underlying `StateMachine` instance must respect the same access discipline.
5. **Toolchain TCB:** LemmaScript, Dafny/Z3, `lemmascript-quint`, and `quint`.
6. **Out-of-scope Raft extensions:** Linearizable reads (`ReadIndex`), exactly-once client deduplication (§6.3), chunked `InstallSnapshot`, leader transfer, and formal proofs of Pre-Vote/CheckQuorum liveness.

---

## 8. Incremental Implementation Plan (Independently Reviewable Milestones)

Each milestone lands as a standalone commit/PR leaving Dafny, Quint, mutation gates, MBT, unit/integration tests, and `demo:cluster` green.

### Milestone 1 — Semantic Log Entries, Unique Configs & Strict Codecs (`src/raft.ts`, `src/raft.dfy`, `src/codec.ts`)
- **Scope:**
  - Introduce `ClusterConfig`, `EntryPayload`, `LogEntry = { term, payload }`, `IndexedCommand`, `hasValidMembers`, `isValidVotingConfig`, `isValidConfigPayload`, `lastConfigOffsetInPrefix`, and `hasValidConfigAfterPrefix` in `src/raft.ts`.
  - Upgrade `canCompactLog` (requiring `compactTo <= lastApplied`, `compactTo === snapshotAppliedIndex`, and `hasValidConfigAfterPrefix`), `canAcceptSnapshot` (requiring `isValidVotingConfig(reqConfig)`), and `logsAgreeUpTo`.
  - Add strict boundary codecs in `src/codec.ts` (`WAL_FORMAT_VERSION = 3`, `RPC_PROTOCOL_VERSION = 2`) rejecting unversioned, untagged, malformed, or duplicate-member payloads fail-closed.
  - Update `src/node.ts`, `src/storage*.ts`, `specs/raft*.qnt`, and tests to use `EntryPayload` directly (deleting legacy `"__raft_cfg__:"` / `"__raft_noop__"` string encoding).
- **Acceptance Criteria:**
  - `npm run verify:core` (0 errors, 0 axioms), `npm run quint:check`, `npm run test:mutate` (all 3 suites passing strict gate), `npm run test:mbt`, `npm test`, and `npm run demo:cluster` all pass.
  - Negative controls **NC-1a**, **NC-5a**, and **NC-5b** fail against injected faults.

### Milestone 2 — Unbounded Recovery Equivalence Proofs & Independent `KVRefModel` (`proofs/raft_recovery.dfy`, `test/state-machine-conformance.test.ts`)
- **Scope:**
  - Register `proofs/raft_recovery.dfy` under `src/raft.ts` in `lemmascript.json`.
  - Formalize the four-state representation (`RepresentsLogicalLog`, `AppliedMatchesLog`, `clusterGenesisCfg` vs. unconfigured joiner) and prove Theorems 2–6 (`extractIndexedCommands_concat`, `effectiveConfig_matches_fold`/`_concat`, `compaction_preserves_recovery_equivalence`, `restart_preserves_recovery_equivalence`, `installSnapshot_preserves_recovery_equivalence`) with 0 axioms.
  - Add `KVRefModel` (independent `Map`-based oracle tracking `lastAppliedIndex`) and `assertStateMachineContract()` in `test/state-machine-conformance.test.ts`, testing `KVStateMachine` on adversarial prototype keys, compaction, `FileStorage` reload, and in-place restart.
- **Acceptance Criteria:**
  - `npm run verify:core` discharges all core VCs + all recovery-equivalence theorems with 0 errors and 0 axioms.
  - Negative control **NC-2** (faulty KV snapshot dropping `"__proto__"`) fails against `KVRefModel`.

### Milestone 3 — Three-Stage `DurabilityGate` & Effect Authorization (`src/raft.ts`, `src/node.ts`, `src/server.ts`)
- **Scope:**
  - Add `GatePhase`, Stage 1–3 pure transition/authorization guards (including originating-request suffix checks for `AppendEntriesResp`, both installed & already-committed branches for `InstallSnapshotResp`, and sequential `confirmSnapshotRestored`/`confirmApplied`), and prove Theorems 7–8 (including ambiguous post-rename disk recovery) in `proofs/raft_recovery.dfy`.
  - Refactor `RaftNode` to separate confirmed `durable` from `pending`, `gatePhase`, and `applyStatus`, exposing `confirmPersist()`, `failPersist()`, `nextEntryToApply()`, `confirmApplied()`, `confirmSnapshotRestored()`, and `failApply()`.
  - Simplify `RaftServer.processReady()` to a thin Stage 1→2→3 I/O driver preserving public `RaftServer` APIs.
- **Acceptance Criteria:**
  - Direct `RaftNode` tests prove: `awaiting_persist` and `halted` emit zero effects; Path 2A immediate commit-advancing heartbeats release acks & apply work without entering `awaiting_persist`; `InstallSnapshot` enters `applyStatus === "restore_pending"` (blocking apply/compaction until `confirmSnapshotRestored`); divergent equal-length `AppendEntriesResp` is unauthorized; delayed `InstallSnapshotResp` over committed logs is authorized; multi-entry `[NoOp, A, B]` batches advance `lastApplied` strictly one index at a time; and an exception in `apply()`/`restore()` invokes `failApply()` and halts the node until full state-machine reconstruction from `durable`.
  - All integration tests (including persistence failure injection, dir `fsync` `EIO`, `HttpTransport`, and `demo:cluster`) pass.
  - Negative controls **NC-3** and **NC-4** pass.

### Milestone 4 — Integrated Quint Spec, Zero-Reconstruction MBT & Negative-Control Suite (`specs/raft_integrated.qnt`, `test/mbt-integrated.ts`, `test/negative-controls.test.ts`)
- **Scope:**
  - Author `specs/raft_integrated.qnt` (4 nodes: `C_old` + joiner `s4`, distinct `disk` & `durable`, `applyStatus`, `persistOk`/`persistFail(diskWroteNew)`/`crashBeforeConfirm(diskWroteNew)`, Path 2A immediate heartbeats, `nextIndex`-driven replication, compaction at `lastApplied`, `InstallSnapshot`, `NoOp` election recovery, step-by-step `applyNext` into `appliedHistory: List[IndexedCommand]`, `failApply`) with all 4 invariants and 11 enforced non-vacuity observations.
  - Author `test/mbt-integrated.ts` replaying `specs/raft_integrated.qnt` against 4 real `RaftNode`s + fault-injectable storage + `HistoryStateMachine` (both with and without `reset()`) with **zero** reconstructed RPCs.
  - Consolidate **NC-1a, NC-1b, NC-2, NC-3, NC-4, NC-5a, NC-5b, NC-6** in `test/negative-controls.test.ts` and wire `raft_integrated.qnt` + `mbt-integrated.ts` into `.github/workflows/verify.yml`.
- **Acceptance Criteria:**
  - `quint run specs/raft_integrated.qnt` passes with 0 invariant violations and 11/11 observations firing (including `ambiguousPersistRecoverNewObs`, `immediateHeartbeatCommitObs`, and `installSnapshotOnJoinerBeforeConfigObs`).
  - `test/mbt-integrated.ts` replays ≥ 100 traces with 0 diffs, 100% required action coverage, and zero synthetic RPC fallbacks.
  - All 8 negative controls fail cleanly against their injected faults in CI, keeping total `verify.yml` runtime under ~4 minutes.
