# Verification Architecture Redesign (`DESIGN_VERIFICATION.md`)

> **Status:** Design proposal — written before implementation for review and alignment.
> **Baseline:** `raft-lemmascript` at `6eb2e00` (+ pending P1/P2 fixes for KV `__proto__` snapshots, mixed-version RPC rejection, Pre-Vote, and MBT entry-kind checks).

---

## 1. Executive Summary & Design Principle

Across four independent reviews of `raft-lemmascript`, we proved 107 Dafny verification conditions, simulated 3,800 Quint traces, ran 26 contract-mutation checks, and replayed 7,657 MBT steps—yet continued finding serious correctness bugs in the seams *between* those layers:

- A `KVStateMachine` write to key `"__proto__"` was acknowledged, readable, and then silently lost after automatic snapshot compaction.
- Untagged entries from legacy WALs or mixed-version `AppendEntries` RPCs were interpreted as application commands, causing split brain and bricking reconfigured joiners despite verified quorum proofs.
- A failed `storage.save()` left mutated consensus state in memory so a subsequent RPC acknowledged undurable entries without saving again.
- Restarting a custom `StateMachine` without `reset()` replayed committed entries onto dirty state and duplicated effects.
- Removing all 434 outgoing log entries—or turning all 434 application commands into no-ops—still passed 5,497 `RaftNode` MBT replay steps.

These failures share one structural root cause: **the verified kernel currently knows only about term/index arithmetic on untyped log arrays, while entry meaning, snapshot equivalence, durability gating, and effect release exist only in unverified imperative glue.**

### Core Principle

> **Every externally observable effect must be justified by the corresponding durable protocol history, and recovery must preserve the meaning of that history.**

Rather than moving async I/O, `node:fs`, `node:http`, or liveness heuristics (Pre-Vote, CheckQuorum, timers) into Dafny, this design adds **three minimal, composable abstractions** to the verified core and connects them to a compact integrated Quint/MBT layer with explicit negative controls:

1. **Semantic Log Entries** (`LogEntry = { term, payload: EntryPayload }`) — first-class `Command`, `Config`, and `NoOp` variants across Dafny, Quint, runtime, wire/WAL codecs, and MBT.
2. **Recovery Equivalence** — verified command-extraction and membership-fold projections proving that `snapshot + suffix` preserves both observable application state (up to an explicit codec round-trip law) and effective cluster membership across compaction, restart, and `InstallSnapshot`.
3. **Two-Phase Effect Authorization (`DurabilityGate`)** — separating confirmed `durable` state from `pending` (unpersisted) transitions and a fail-closed `halted` latch so outbound RPCs, state-machine applies, log truncation, and client acknowledgments can only be authorized from confirmed durable state.

---

## 2. Diagnosis of the Current Verification Boundary

### What Is Currently Inside vs. Outside the Boundary

| Layer | Currently Verified / Checked | Currently Unverified / Blind Spots |
|---|---|---|
| **Dafny (`src/raft.ts` + `src/raft.dfy`)** | Unbounded quorum intersection, log term matching (`mergeLog`), Figure 8 & joint commit index guards, offset-translated index arithmetic (`compactLogSuffix`, `installSnapshotSuffix`), `nextIndexOnReject`. | `LogEntry` has only `{ term, command: string }`—no entry `kind`, no structured `ClusterConfig`, no `effectiveConfig` fold, no `extractCommands` filter, no snapshot semantic meaning, no durability gate, no `compactTo <= lastApplied` or non-empty snapshot-config requirement. |
| **Quint (`specs/raft.qnt`, `raft_snapshot.qnt`, `raft_membership.qnt`)** | Three **separate** specs: §5 core, §7 snapshots, §6 membership (swap + 3→5 expansion). | Siloed by section: compaction × membership (`5ec5c63` #2) was never explored together; persistence failure is unmodeled; application state & duplicate replay are unmodeled; `raft.qnt` picks arbitrary `prevIdx` instead of tracking `nextIndex`, preventing MBT from checking emitted `AppendEntriesReq` directly against the spec. |
| **MBT (`test/mbt-node.ts`)** | Replays `specs/raft.qnt` (§5 only) against 3 `RaftNode` + `MemoryStorage` instances; checks `nodes`, `rvReqs`, `rvResps`, `aeResps`, and (recently) outgoing `AppendEntriesReq` payloads. | Replays §5 only—never exercises snapshots, membership changes, election no-ops, persistence failures, `StateMachine` application, or recovery after restart; still reconstructs `deliverAppendEntries` inputs from Quint rather than delivering only emitted RPCs; has no automated negative controls proving the harness catches injected regressions. |
| **Runtime (`src/node.ts`, `src/server.ts`, `src/storage.ts`, `src/kv.ts`)** | Covered by 33 unit/integration tests and `demo:cluster`. | `RaftNode` mutates in-memory durable fields *eagerly before* `storage.save()` completes; fail-closed persistence lives only in `RaftServer`; `recomputeConfigFromLog()` and compaction config scanning are hand-written outside `src/raft.ts`; `KVStateMachine` serialization had no independent reference-model check. |

### Four Structural Gaps Exposed by Historical Bugs

1. **Untyped log semantics:** Stringly-typed internal entries (`"__raft_cfg__:..."`, `"__raft_noop__"`) forced `RaftNode` to parse JSON strings to compute voting membership, while `src/raft.ts` saw opaque strings. Every boundary (WAL load, RPC receive, MBT projection, state-machine apply) had to remember the convention independently—and repeatedly drifted.
2. **Index-only compaction proofs:** Proving `compactLogSuffix` shifts indices by `compactTo - snapshotIndex` says nothing about *what the discarded prefix meant*—neither its effect on voting membership (allowing empty-config snapshots on joiners) nor its effect on application state (allowing `"__proto__"` loss or restart double-apply).
3. **Eager mutation before durability:** Because `RaftNode` mutated `currentTerm`, `votedFor`, and `log` in place before `storage.save()` finished, durability enforcement depended entirely on `RaftServer` remembering to halt the node on every error path. Any caller or missed error path could emit RPCs backed by undurable memory.
4. **Siloed specs + permissive MBT:** Splitting §5, §6, and §7 across separate Quint modules left cross-feature interactions unchecked, while MBT reconstructed requests from the model and lacked negative controls to expose projection omissions.

---

## 3. Proposed Abstractions & Invariants

All new verified abstractions stay pure, small, and directly within the LemmaScript + `lemmascript-quint` subset (records, discriminated unions, arrays, `Set`, `Map`, bounded quantifiers, structural folds—no `undefined`/`null` unions or async I/O).

### 3.1 Semantic Log Entries

Replace `{ term: number; command: string }` in `src/raft.ts` with a structured payload ADT while keeping `term` at the top level so all existing term-comparison helpers remain clean:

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

**Why `{ term, payload: EntryPayload }` instead of a flat 3-variant `LogEntry` or string-tagged record?**
- **Simpler than a flat 3-variant `LogEntry`:** Every term lookup (`log[i].term`, `termAt`, `prevLogMatches`, `canCommitIndex`, `findFirstConflict`) reads `entry.term` directly with zero tag-projection boilerplate in Dafny or Quint.
- **Stronger than `{ term, kind, command }`:** Makes illegal states unrepresentable—`"command"` cannot carry a config, `"config"` carries structured membership arrays directly (eliminating `"__raft_cfg__:"` string encoding and `JSON.parse` inside consensus logic), and `"noop"` carries no payload (eliminating `"__raft_noop__"`).
- **Toolchain fit:** LemmaScript compiles `EntryPayload` directly to a Dafny `datatype`; `lemmascript-quint` already supports discriminated unions (emitting sum types, `EntryPayload_is_*` tag tests, and total field projections, as proved in `runoff-lemmascript`).
- **Strict boundary codecs:** `decodePersistedState` (requiring `formatVersion === 3`) and `decodeRaftMessage` (requiring `protocolVersion === 2` and well-typed `EntryPayload` objects) sit at the JSON I/O boundary and reject unversioned, untagged, or malformed payloads fail-closed before they can reach `RaftNode`.

**Immediate structural consequence:** Because `mergeLog`, `compactLogSuffix`, `installSnapshotSuffix`, `takePrefix`, `sliceFrom`, and `concatLogs` already prove element-wise equality (`\result[i] === log[...]`), upgrading `LogEntry` automatically upgrades all existing log-reconciliation and compaction proofs to preserve **term, kind, and payload**. `logsAgreeUpTo` upgrades from comparing `(term, command)` to full structural `LogEntry` equality.

---

### 3.2 Recovery Equivalence (Logical History ↔ Physical State)

Define the exact relationship between a node's **logical committed history** `H` (a sequence of `LogEntry`s from index `1..commitIndex`) and its **physical representation** `(bootstrapConfig, snapshotIndex, snapshotData, snapshotConfig, logSuffix, lastApplied)` using three small verified functions in `src/raft.ts`:

```ts
export function isValidVotingConfig(cfg: ClusterConfig): boolean
// cfg.oldMembers.length >= 1 && (!cfg.inJoint || cfg.newMembers.length >= 1)

export function extractCommands(entries: LogEntry[]): string[]
// Pure structural list fold preserving only { tag: "command" } payloads in exact order.

export function effectiveConfig(base: ClusterConfig, entries: LogEntry[]): ClusterConfig
// Pure structural fold starting from `base`, updating only on { tag: "config" } entries.
```

*(Toolchain note: `lemmascript-quint`'s built-in fold lowering currently covers sum, first-match, repeat, map, and slice-update—not arbitrary filter/accumulator folds. Thus `extractCommands` and `effectiveConfig` are proved unbounded in Dafny, while Quint uses one-line `foldl` expressions checked against their emitted `_ensures` predicates—requiring zero changes to `lemmascript-quint` itself.)*

#### Upgraded Verified Guards in `src/raft.ts`

1. **Compaction guard (`canCompactLog`):**
   ```
   compactTo > snapshotIndex
   && compactTo <= commitIndex
   && compactTo <= lastApplied
   && isValidVotingConfig(effectiveConfig(snapshotConfig, takePrefix(log, compactTo - snapshotIndex)))
   ```
   This moves both the **non-empty membership check** (`5ec5c63` #2) and the **applied-before-compact check** directly into the verified core.
2. **Snapshot admission guard (`canAcceptSnapshot`):**
   ```
   reqTerm >= currentTerm
   && lastIncludedIndex > snapshotIndex
   && lastIncludedIndex > commitIndex
   && isValidVotingConfig(reqConfig)
   ```
   Rejects empty-membership snapshots at the verified guard level rather than via ad-hoc checks in `RaftNode`.

#### Abstract State-Machine & Codec Laws (Parameterized Proof)

To avoid coupling the Raft kernel to `KVStateMachine` or `JSON.stringify`, recovery proofs in a companion Dafny proof file (`proofs/raft_recovery.dfy`, registered via `lemmascript.json`'s `proof-files`) parameterize over an abstract deterministic state machine:

- `type AppState` with distinguished `InitState: AppState`
- `function ApplyCmd(s: AppState, cmd: string): AppState`
- `function ApplyAll(s: AppState, cmds: seq<string>): AppState` (left fold of `ApplyCmd`)
- `function Encode(s: AppState): string`, `function Decode(d: string): AppState`
- **Explicit Codec Round-Trip Hypothesis (dischargeable empirically per concrete `StateMachine`):**
  $$\forall s \in \text{ReachableAppState}.\quad \text{Decode}(\text{Encode}(s)) \equiv s$$
- **Explicit Reset Hypothesis:**
  Fresh construction starts at `InitState`; in-place restart with `snapshotIndex == 0` invokes `reset()` or `Decode(Encode(InitState))`, both yielding `InitState`.

**Physical Representation Invariant (`RepresentsHistory(phys, H, bootstrapCfg)`):**
A node's physical state `(snapshotIndex, snapshotData, snapshotConfig, suffix)` accurately represents logical history `H` iff:
1. `0 <= snapshotIndex <= |H|` and `suffix == H[snapshotIndex..]`
2. `snapshotIndex > 0 ==> isValidVotingConfig(snapshotConfig)`
3. `snapshotConfig == effectiveConfig(bootstrapCfg, H[0..snapshotIndex])`
4. `snapshotIndex > 0 ==> Decode(snapshotData) == ApplyAll(InitState, extractCommands(H[0..snapshotIndex]))`
5. `snapshotIndex == 0 ==> snapshotData == ""` *(fresh empty storage never calls `Decode("")`)*

Given `RepresentsHistory`, the **Recovered Observable State** at any committed index `c` (`snapshotIndex <= c <= |H|`) is defined as:

```
RecoverState(phys, c) =
  let base = if phys.snapshotIndex > 0 then Decode(phys.snapshotData) else InitState
  ApplyAll(base, extractCommands(phys.suffix[0 .. c - phys.snapshotIndex]))
```

And **Effective Membership** is:

```
RecoverConfig(phys) = effectiveConfig(phys.snapshotConfig, phys.suffix)
```

---

### 3.3 Two-Phase Effect Authorization (`DurabilityGate`)

To enforce *"no externally observable effect before its justifying state is durable"* inside the verified boundary—without dragging `Promise`s or disk I/O into Dafny—split `NodeReady` into a **two-phase commit protocol between the pure core and the I/O shell**:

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

#### Lifecycle Rules (Verified Pure State Machine)

1. **`durable: DurableState`** always holds the **last confirmed-persisted** state—never mutated speculatively.
2. When a protocol step produces `(nextDurable, effects)`:
   - **If `durableEquals(durable, nextDurable)`** (no durable mutation, e.g., periodic heartbeat or leader `matchIndex` update):
     - Stay in `"ready"` and release `effects` immediately—subject to the authorization predicates below against `durable`.
   - **If `nextDurable` differs from `durable`** (term bump, vote grant, log append/merge, `C_new` append, compaction, or `InstallSnapshot`):
     - Enter `"awaiting_persist"`, storing `(nextDurable, nextVolatile, deferredEffects)` in `pending`.
     - **Release zero effects** until persistence completes.
     - While in `"awaiting_persist"`, **no new protocol transition may execute** (calling `step`/`tick`/`propose` returns a rejected/no-op result).
3. **`confirmPersist()`** (called by the shell *only* after `await storage.save(nextDurable)` resolves):
   - Requires `phase === "awaiting_persist"`.
   - Atomically commits `durable := pending.nextDurable`, `volatile := pending.nextVolatile`, `pending := null`, `phase := "ready"`.
   - Returns `pending.deferredEffects` (all justified by the newly confirmed `durable` state!).
4. **`failPersist()`** (called by the shell on *any* storage error):
   - Sets `pending := null`, `phase := "halted"`.
   - Leaves `durable` untouched and discards `deferredEffects`.
   - While `phase === "halted"`, **every transition (`step`, `tick`, `propose`, `proposeConfigChange`, `compact`, `confirmPersist`) is a strict no-op returning zero effects** until a fresh node instance recovers from storage.

#### Explicit Effect Authorization Predicates (Verified in `src/raft.ts`)

Every effect released by `confirmPersist()` or a non-mutating `"ready"` step must satisfy its corresponding pure guard evaluated against the **confirmed** `durable` state (`phase === "ready"`):

| Effect | Authorization Condition (all require `phase === "ready"`) |
|---|---|
| **Send `RequestVoteResp(term, to, granted)`** | `term === durable.currentTerm` and (`granted ==> durable.votedFor === to`). |
| **Send `AppendEntriesResp(term, success, matchIdx)`** | `term === durable.currentTerm` and (`success ==> matchIdx <= snapLastLogIndex(durable.snapshotIndex, durable.log)`). |
| **Send `InstallSnapshotResp(term, success, matchIdx)`** | `term === durable.currentTerm` and (`success ==> durable.snapshotIndex >= matchIdx && isValidVotingConfig(durable.snapshotConfig)`). |
| **Apply command `(index, cmd)` to `StateMachine`** | `index === lastApplied + 1 && index <= commitIndex && index > durable.snapshotIndex && durable.log[index - durable.snapshotIndex - 1].payload === Command(cmd)`. |
| **Complete client proposal `(index, term)` as `ok: true`** | `index <= lastApplied` and the entry applied at `index` had `term === proposal.term && payload.tag === "command"` (checked before advancing `lastApplied` or discarding prefix). |
| **Compact log to `compactTo`** | `canCompactLog(durable.snapshotIndex, commitIndex, lastApplied, durable.snapshotConfig, durable.log, compactTo)`. |
| **Install snapshot `(lastIncludedIndex, reqConfig)`** | `canAcceptSnapshot(durable.currentTerm, reqTerm, durable.snapshotIndex, commitIndex, lastIncludedIndex, reqConfig)` and `appliedSnapshotIndex := lastIncludedIndex`. |

**Why this is minimal yet decisive:**
- Notice how `RaftServer` shrinks to a dumb ~60-line I/O pump: serialize work → ask `RaftNode` to propose a transition → if `awaiting_persist`, `await storage.save(...)` → call `confirmPersist()` or `failPersist()` → execute returned authorized effects.
- Even if a future bug in `RaftServer` (or a third-party caller using `RaftNode` directly) forgets to stop delivering RPCs after a failed `storage.save()`, **`RaftNode` itself cannot acknowledge undurable state** because `durable` was never mutated and `phase === "halted"` blocks all effects!

---

## 4. Boundary Shift: What Moves Into the Verified Kernel vs. What Stays Out

| Responsibility | Current Location | Proposed Location |
|---|---|---|
| Entry type (`Command` / `Config` / `NoOp`) & structured `ClusterConfig` | Unverified `src/node.ts` + `src/storage-memory.ts` (string conventions / optional `kind`) | **Verified `src/raft.ts`** (first-class ADT `EntryPayload`, exported to Dafny & Quint) |
| Config recomputation from snapshot + log suffix (`recomputeConfigFromLog`, compaction config scan) | Unverified loops in `src/node.ts` | **Verified `src/raft.ts`** (`effectiveConfig`, `isValidVotingConfig`) |
| Filtering committed entries to application commands (`kind === "command"`) | Unverified `if` in `src/server.ts` | **Verified `src/raft.ts`** (`extractCommands`, `canApplyEntry`) |
| Non-empty snapshot membership & `compactTo <= lastApplied` checks | Ad-hoc `if` in `src/node.ts` | **Verified `src/raft.ts`** (`canCompactLog`, `canAcceptSnapshot`) |
| Two-phase durability gate (`ready` / `awaiting_persist` / `halted`) & effect-authorization guards | Unverified eager mutation in `src/node.ts` + ad-hoc `try/catch` in `src/server.ts` | **Verified `src/raft.ts`** (pure gate state + authorization predicates) enforced structurally by `RaftNode` |
| Recovery equivalence (compaction, restart, `InstallSnapshot`) | Unproved | **Verified `proofs/raft_recovery.dfy`** (unbounded Dafny lemmas) + **Quint `raft_integrated.qnt`** + **independent `KVRefModel` conformance tests** |
| Wire & WAL versioned JSON decoding (`formatVersion`, `protocolVersion`) | `src/storage-memory.ts` + `src/node.ts` | **Stays at typed boundary codec** (`src/codec.ts`) — strict fail-closed validation tested with legacy/malformed vectors |
| Async `Promise` queue, timers (`setInterval`), `FileStorage` (`node:fs` `fsync`/`rename`), `HttpTransport` (`node:http`) | `src/server.ts`, `src/storage.ts`, `src/transport.ts` | **Stays outside verified kernel** — kept thin and covered by integration + fault-injection tests |
| Liveness & disruption heuristics (randomized timeouts, `nextIndex` hints, Pre-Vote §9.6, CheckQuorum, removed-peer catch-up) | `src/node.ts` | **Stays outside safety kernel** (except `nextIndex >= matchIndex + 1` safety bound) — covered by deterministic simulation & integration tests |
| React UI (`src/App.tsx`, `src/LiveClusterDemo.tsx`) | `src/` | **Stays outside verified kernel** |

---

## 5. Concrete Theorems, Quint Invariants, and Runtime Conformance Checks

### 5.1 Proposed Unbounded Dafny Theorems (`src/raft.ts` + `proofs/raft_recovery.dfy`)

All existing 107 VCs remain (upgraded to structured `LogEntry`). We add **7 focused theorems**:

1. **`mergeLog_preserves_semantic_entries`** *(upgraded automatically from `mergeLog_ensures`)*:
   For all logs `L`, `entries`, and `prevLogIndex`, `mergeLog` preserves exact `LogEntry` (`term` + `EntryPayload`) on the matched prefix and installs exact `LogEntry` on the divergent suffix; reordered matching RPCs return `L` identically.
2. **`extractCommands_concat` (Command Homomorphism):**
   `extractCommands(concatLogs(a, b)) == extractCommands(a) + extractCommands(b)` for all `a, b: seq<LogEntry>`.
3. **`effectiveConfig_concat` (Membership Fold Homomorphism):**
   `effectiveConfig(base, concatLogs(a, b)) == effectiveConfig(effectiveConfig(base, a), b)` for all `base, a, b`.
4. **`compaction_preserves_recovery_equivalence`:**
   Assuming `RepresentsHistory(phys, H, bootstrapCfg)` and `canCompactLog(..., compactTo)` and the Codec Round-Trip Law (`Decode(Encode(s)) == s`), compacting `phys` to `compactTo` produces `phys'` satisfying:
   - `RepresentsHistory(phys', H, bootstrapCfg)`,
   - `RecoverState(phys', c) == RecoverState(phys, c)` for all `c` with `compactTo <= c <= |H|`,
   - `RecoverConfig(phys') == RecoverConfig(phys)`, and
   - `isValidVotingConfig(phys'.snapshotConfig)`.
5. **`restart_preserves_recovery_equivalence`:**
   Assuming `RepresentsHistory(phys, H, bootstrapCfg)` and the Reset + Codec Round-Trip Laws, restarting from `phys` and replaying committed entries up to any `c` (`phys.snapshotIndex <= c <= |H|`) yields `ApplyAll(InitState, extractCommands(H[0..c]))` (zero lost commands, zero duplicate applies, zero leaked `Config`/`NoOp` entries) and `effectiveConfig(bootstrapCfg, H)`.
6. **`installSnapshot_preserves_recovery_equivalence`:**
   Assuming incoming snapshot `(lastIncludedIndex, snapData, snapConfig)` accurately represents `H[0..lastIncludedIndex]` and `canAcceptSnapshot(...)` holds, installing the snapshot and retaining `installSnapshotSuffix(...)` preserves `RepresentsHistory` and `RecoverState`/`RecoverConfig` (including §7 Step 6 suffix retention when the boundary term matches and `H` agrees with the retained suffix).
7. **`durabilityGate_effect_soundness`:**
   Under the two-phase gate transitions (`proposePersist`, `confirmPersist`, `failPersist`):
   - `phase == "awaiting_persist"` emits empty effects;
   - `phase == "halted"` is absorbing (all transitions emit empty effects and leave `durable` unchanged);
   - Every effect emitted by `confirmPersist()` satisfies its authorization predicate against the *committed* `durable` state.

### 5.2 Proposed Quint Specification & Invariants (`specs/raft_integrated.qnt`)

Keep the three existing focused specs (`specs/raft.qnt`, `specs/raft_snapshot.qnt`, `specs/raft_membership.qnt`) upgraded to semantic `LogEntry` for fast contract-mutation CI (`scripts/mutate.mjs`). Add **one compact integrated spec** `specs/raft_integrated.qnt`:

- **Deliberately tight bounds (to keep randomized simulation & MBT fast):**
  - 4 nodes: `C_old = {s1, s2, s3}`, joiner `s4` (initialized with empty voting config `oldMembers = []`), reconfiguring `C_old → (C_old, {s2, s3, s4}) → {s2, s3, s4}`.
  - `MAX_TERM = 3`, `MAX_LOG = 5`, two non-idempotent application commands (`"A"`, `"B"`), plus `Config` and `NoOp` entries.
  - Abstract application state per node: **`appliedCmds: List[str]`** (the exact sequence of commands delivered to `StateMachine.apply()`, which makes *any* missing, reordered, duplicated, or non-command apply immediately fail!).
  - **`sendReplication(leader, peer)` driven by `nextIndex[peer]`**: emits `InstallSnapshotReq` when `nextIndex[peer] <= durable.snapshotIndex` and `AppendEntriesReq` with the exact log suffix from `nextIndex[peer]` otherwise—matching real `RaftNode.buildReplicationMsg()` 1-to-1!
  - Explicit `persistOk(id)`, `persistFail(id)`, `compact(id, compactTo)`, `crashAndRecover(id)`, and `clientAck(id, idx)`.

- **Global Invariants Checked on Every Step:**
  1. **`CoreRaftSafetyInv`:** `ElectionSafetyInv`, `LogMatchingInv` (full `EntryPayload` equality), `LeaderCompletenessInv`, `StateMachineSafetyInv`.
  2. **`EffectAuthorizationInv`:**
     - Every `RequestVoteResp(granted=true)` in the network bag is backed by `durable.currentTerm >= resp.term` (and if equal, `durable.votedFor == resp.to`) on the sender (unless crashed after persisting).
     - Every `AppendEntriesResp(success=true, matchIdx)` and `InstallSnapshotResp(success=true, matchIdx)` was emitted only after the sender's `durable` state contained `matchIdx` (never from `pending` or `halted`).
     - No node in `halted` or `awaiting_persist` has pending unreleased effects leaked into the network bag or `appliedCmds`.
  3. **`RecoveryEquivalenceInv`:**
     - For every non-halted node `n`: `n.appliedCmds == extractCommands(globalCommitted[1..n.lastApplied])`.
     - For every node `n` with `n.durable.snapshotIndex > 0`: `n.snapshotCmds == extractCommands(globalCommitted[1..n.durable.snapshotIndex])` and `isValidVotingConfig(n.durable.snapshotConfig)`.
     - For every node `n`: `n.activeConfig == effectiveConfig(n.durable.snapshotConfig, n.durable.log)` and `n.activeConfig == effectiveConfig(bootstrapConfig(n.id), logicalLog(n))`.
  4. **`ClientAckDurabilityInv`:**
     - Every completed client proposal `(idx, term, cmd)` matches `globalCommitted[idx] == { term, payload: Command(cmd) }`.
  5. **Enforced Non-Vacuity Observations (must all fire during simulation):**
     `persistFailObs`, `recoverFromHaltedObs`, `compactAfterApplyObs`, `installSnapshotObs`, `reconfigWithJoinerObs`, `joinerRefusesEmptyCompactObs`, `noopRecoversPriorCommitObs`, `clientAckObs`.

### 5.3 Runtime Conformance Checks & Independent Reference Models

1. **Integrated Zero-Reconstruction MBT (`test/mbt-integrated.ts`):**
   - Drives 4 real `RaftNode` instances + a fault-injectable `MemoryStorage` + a non-idempotent `HistoryStateMachine` (recording the exact `string[]` of applied commands, implementing strict JSON `snapshot`/`restore` with **no** `reset()` method on half the nodes and `reset()` on the other half!).
   - **Strict emission matching:** Every single RPC delivered (`RVReq`, `RVResp`, `AEReq`, `AEResp`, `SnapReq`, `SnapResp`) is drawn verbatim from the `RaftNode` emission bag—**zero** messages reconstructed from Quint!
   - Projects and compares on **every step**: confirmed `durable` state (including `EntryPayload` kind + structured config), `gatePhase` (`ready` / `awaiting_persist` / `halted`), `role`, `commitIndex`, `lastApplied`, `activeConfig`, `nextIndex`/`matchIndex`, `appliedCmds`, and all 6 RPC bags!
2. **Independent `KVRefModel` & `StateMachine` Contract Harness (`test/state-machine-conformance.test.ts`):**
   - A standalone ~40-line `KVRefModel` using a plain ES `Map<string, string>` (zero JSON, zero plain-object property assignment) replaying raw committed commands from index 1.
   - Property-based randomized trace runner (seeded, deterministic) testing `KVStateMachine` across `set`/`del`/`cas` over adversarial keys (`"__proto__"`, `"constructor"`, `"toString"`, `"valueOf"`, `"hasOwnProperty"`, `""`, `"\u0000"`, JSON strings), interleaved with `snapshot()`/`restore()`, in-place restarts (with and without `reset()`), and `FileStorage` round-trips, asserting full key-space equality with `KVRefModel`.
   - Reusable `assertStateMachineContract(makeMachine, sampleCommands)` helper that any custom `StateMachine` can run to empirically discharge the Codec Round-Trip and Reset assumptions required by Theorems 4–6!
3. **Mandatory Negative-Control Suite (`test/negative-controls.test.ts`):**
   Automated tests that deliberately inject 6 concrete historical faults into isolated test harnesses/drivers and assert that the corresponding verification layer **fails loudly**:
   - **NC-1 (Semantic kind corruption):** Mutate outgoing `Command` → `NoOp` or strip `payload.tag` → integrated MBT + RPC decoder MUST fail.
   - **NC-2 (Snapshot key loss):** Faulty `StateMachine` dropping `"__proto__"` in `snapshot()` → `KVRefModel` conformance test MUST fail.
   - **NC-3 (Pre-persistence effect leak):** Release `AppendEntriesResp` before `confirmPersist()` or after `failPersist()` → `DurabilityGate` invariant + integrated MBT MUST fail.
   - **NC-4 (Missing restart reset):** Omit initial-snapshot restore on restart with `snapshotIndex === 0` → non-idempotent `HistoryStateMachine` recovery check MUST fail.
   - **NC-5 (Empty-config compaction):** Bypass `isValidVotingConfig` in `canCompactLog` → Dafny/unit guard + Quint `RecoveryEquivalenceInv` MUST fail.
   - **NC-6 (Weakened protocol contract):** Existing `verifyMutationReport` negative tests (killed mutant surviving, unexpected runtime/typecheck error) MUST fail non-zero.

---

## 6. Historical Bug → Verification Layer Mapping

Every safety and verification-blind-spot bug found across `dda1ec0`, `5ec5c63`, `9cf512a`, and `6eb2e00`:

| # | Historical Bug | Revision | How the New Architecture Prevents or Catches It |
|---|---|---|---|
| 1 | Joiners treated all peers as voters → 3→5 split brain | `dda1ec0` #1, #5 | **Quint `raft_integrated.qnt` + `raft_membership.qnt` + integrated MBT** (joiner starts `oldMembers = []`, replayed directly against `RaftNode`). |
| 2 | Failed `storage.save()` left mutated state in memory; retransmitted AE acked undurable entries | `dda1ec0` #2, #7 | **Structurally impossible via `DurabilityGate`** (`durable` unmutated until `confirmPersist()`; `failPersist()` latches `halted`) + **Dafny Theorem 7** + **Quint `persistFail` & `EffectAuthorizationInv`** + **NC-3**. |
| 3 | Stale AE rejection rewound `nextIndex < matchIndex + 1` | `dda1ec0` #3 | **Verified `nextIndexOnReject` + MBT `nextIndex` invariant** (now exercised end-to-end with snapshots in `test/mbt-integrated.ts`). |
| 4 | Committed entries unapplied after full-cluster restart | `dda1ec0` #4 | **Quint `raft_integrated.qnt` (`NoOp` on election + `noopRecoversPriorCommitObs`) + integrated MBT `appliedCmds` check**. |
| 5 | Original node restarted with empty storage reconstructed 5-node voter set → split brain | `5ec5c63` #1 | **Explicit immutable `bootstrapConfig` in `RepresentsHistory` + Quint `crashAndRecover` + integrated MBT**. |
| 6 | Joiner compacted entries before first config → empty-membership snapshot bricked cluster | `5ec5c63` #2 | **Deductively blocked by verified `canCompactLog` & `canAcceptSnapshot` (`isValidVotingConfig`) + Dafny Theorem 4 + Quint `RecoveryEquivalenceInv` + NC-5**. |
| 7 | Directory `fsync` `EIO` swallowed, acking undurable write | `5ec5c63` #4 | **Still an OS/I/O boundary concern** (kept in `FileStorage` failure-injection tests); once `FileStorage` propagates the error, **`DurabilityGate.failPersist()`** guarantees zero subsequent effects. |
| 8 | Application commands (`__raft_noop__`, `__raft_cfg__:...`) collided with internal entries | `5ec5c63` #5 | **Structurally impossible via `EntryPayload` ADT** (`Command` vs `Config` vs `NoOp` are disjoint constructors; zero string prefixes). |
| 9 | Fresh startup called `restore("")`, crashing JSON state machines | `5ec5c63` #6 | **Formalized in `RepresentsHistory` (`snapshotIndex == 0 ==> snapshotData == ""`, never calling `Decode("")`) + `assertStateMachineContract`**. |
| 10 | MBT concealed inverted vote/append responses, empty AE payloads, and corrupted entry `kind` | `dda1ec0` #6, `5ec5c63` #7, `9cf512a` #4, `6eb2e00` #4 | **Zero-reconstruction `test/mbt-integrated.ts`** (all 6 RPC types pulled verbatim from `RaftNode` emissions, full `EntryPayload` comparison) + **NC-1**. |
| 11 | Legacy untagged WAL replay caused split brain & data loss | `9cf512a` #1 | **Strict versioned boundary codec (`formatVersion` + required `EntryPayload` schema)** — rejects unversioned/untagged WALs fail-closed before reaching kernel. |
| 12 | In-place restart duplicated custom `StateMachine` effects when `reset()` omitted | `9cf512a` #3 | **Dafny Theorem 5 (Reset Hypothesis) + Quint `crashAndRecover` (`appliedCmds` non-idempotent list) + integrated MBT (`HistoryStateMachine` without `reset()`) + NC-4**. |
| 13 | `KVStateMachine` silently lost `"__proto__"` on snapshot compaction | `6eb2e00` #1 | **Independent `KVRefModel` + `assertStateMachineContract` adversarial key suite + NC-2**. |
| 14 | Mixed-version untagged `AppendEntriesReq` committed config as command on joiners | `6eb2e00` #2 | **Strict RPC boundary codec + `EntryPayload` validation** before any `RaftNode` state transition + **NC-1**. |
| 15 | Mutation CI reported results without failing on regressions | `9cf512a` #5 | **Enforced `scripts/mutate.mjs` gate + NC-6** (already implemented). |

*Explicitly outside this table (intentionally out of scope per Section 7):* liveness/disruption bugs (`5ec5c63` #3 removed follower, `9cf512a` #2 CheckQuorum, `6eb2e00` #3 Pre-Vote), async `Promise` queue deadlocks (`propose()`), and UI presentation copy.

---

## 7. Remaining Trusted Assumptions & Explicit Limitations

Even after this redesign, the proof boundary rests on explicit trusted assumptions—each stated upfront rather than hidden:

1. **State-machine & codec laws (`Decode(Encode(s)) == s`, determinism, clean reset):** Dafny proves recovery equivalence *assuming* these laws for an abstract `AppState`. For `KVStateMachine` (and user state machines), they are discharged **empirically** via `KVRefModel` and `assertStateMachineContract`, not proved over JavaScript's `JSON.stringify`/`JSON.parse` engine.
2. **Bounded Quint simulation (safety only):** `specs/raft_integrated.qnt` explores finite bounds (4 nodes, `MAX_TERM = 3`, `MAX_LOG = 5`) via randomized simulation (`quint run`). It checks safety, effect authorization, and recovery equivalence—not exhaustive state spaces (unless TLC is later added) and **not liveness** under partial synchrony.
3. **Storage & filesystem durability (`FileStorage`):** We trust Node.js `fs` and the OS/filesystem to honor `fsync` + atomic `rename` + directory `fsync` once `FileStorage.save()` resolves, and to propagate genuine I/O errors as rejected promises so `RaftServer` invokes `failPersist()`.
4. **Async runtime & network plumbing (`RaftServer`, `HttpTransport`):** Queue serialization (enforcing single in-flight `awaiting_persist` transition), HTTP framing, and timer scheduling sit outside Dafny/Quint and remain verified by integration tests and `demo:cluster`. (The `DurabilityGate` ensures that even a scheduling bug trying to step while `awaiting_persist` or `halted` cannot leak unauthorized effects, though it cannot prevent an async queue deadlock.)
5. **Toolchain TCB:** LemmaScript's TypeScript→Dafny transpiler, Dafny/Z3, `lemmascript-quint`'s Typed-IR→Quint emitter, and `quint`.
6. **Out-of-scope Raft extensions:** Linearizable reads (`ReadIndex`), exactly-once client deduplication (§6.3), chunked `InstallSnapshot`, leader transfer, and formal proofs of Pre-Vote/CheckQuorum liveness remain outside the verified kernel.

---

## 8. Incremental Implementation Plan (Independently Reviewable Milestones)

Each milestone lands as a self-contained PR/commit that leaves all existing tests, Dafny VCs, Quint checks, and mutation gates green.

### Milestone 1 — Semantic Log Entries & Verified Projections (`src/raft.ts`, `src/raft.dfy`, `src/codec.ts`)
- **Scope:**
  - Introduce `ClusterConfig`, `EntryPayload` (`command` / `config` / `noop`), and structured `LogEntry = { term, payload }` in `src/raft.ts`.
  - Add `isValidVotingConfig`, `extractCommands`, and `effectiveConfig` in `src/raft.ts`; upgrade `canCompactLog` (adding `lastApplied` and `isValidVotingConfig`) and `canAcceptSnapshot` (adding `isValidVotingConfig`); update `logsAgreeUpTo`.
  - Add strict versioned boundary codecs in `src/codec.ts` (`WAL_FORMAT_VERSION = 3`, `RPC_PROTOCOL_VERSION = 2`) rejecting unversioned/untagged/malformed WALs and RPCs fail-closed.
  - Update `src/node.ts`, `src/storage-memory.ts`, `src/storage.ts`, `specs/raft*.qnt`, and existing tests to use `EntryPayload` directly (removing `"__raft_cfg__:"` / `"__raft_noop__"` string encoding from consensus code).
- **Acceptance Criteria:**
  - `npm run verify:core` (0 errors, 0 axioms), `npm run quint:check`, `npm run test:mutate` (all 3 suites passing strict gate), `npm run test:mbt`, `npm test`, and `npm run demo:cluster` all green.
  - Negative control **NC-1** passes (stripping/corrupting `payload.tag` fails boundary decoder & MBT).

### Milestone 2 — Unbounded Recovery Equivalence Proofs & Independent `KVRefModel` (`proofs/raft_recovery.dfy`, `test/state-machine-conformance.test.ts`)
- **Scope:**
  - Add `lemmascript.json` registering `proofs/raft_recovery.dfy` under `src/raft.ts`.
  - Prove Theorems 2–6 (`extractCommands_concat`, `effectiveConfig_concat`, `compaction_preserves_recovery_equivalence`, `restart_preserves_recovery_equivalence`, `installSnapshot_preserves_recovery_equivalence`) with zero axioms (explicit hypotheses on `Decode(Encode(s)) == s` and `InitState`).
  - Add `KVRefModel` (independent `Map`-based oracle) and reusable `assertStateMachineContract()` harness in `test/state-machine-conformance.test.ts`, testing `KVStateMachine` across randomized adversarial key traces (`__proto__`, `constructor`, `toString`, etc.) + compaction + `FileStorage` restart.
- **Acceptance Criteria:**
  - `npm run verify:core` discharges all core VCs + all recovery-equivalence theorems with 0 errors and 0 axioms.
  - Negative controls **NC-2** (faulty KV snapshot dropping `"__proto__"`) and **NC-5** (empty-config compaction) fail as expected.

### Milestone 3 — Two-Phase Effect Authorization (`DurabilityGate`) (`src/raft.ts`, `src/node.ts`, `src/server.ts`)
- **Scope:**
  - Add pure `GatePhase` (`ready` / `awaiting_persist` / `halted`), `DurabilityGate` transition rules, and the 6 pure effect-authorization predicates to `src/raft.ts` (and prove Theorem 7 in `proofs/raft_recovery.dfy`).
  - Refactor `RaftNode` to hold confirmed `durable`, `pending`, and `gatePhase`—never mutating `durable` speculatively—exposing `confirmPersist()` and `failPersist()`.
  - Simplify `RaftServer.processReady()` to a thin two-phase driver (`save` → `confirmPersist` / `failPersist` → execute authorized effects) while keeping existing public `RaftServer` APIs intact.
- **Acceptance Criteria:**
  - Direct `RaftNode` unit tests confirm: calling `stepMessage()` while `awaiting_persist` or after `failPersist()` emits zero messages/applies/acks and leaves `durable` untouched.
  - All existing integration tests (including persistence failure injection, dir `fsync` `EIO`, `HttpTransport`, and `demo:cluster`) pass without regression.
  - Negative control **NC-3** passes.

### Milestone 4 — Integrated Quint Spec, Zero-Reconstruction MBT & Full Negative-Control Suite (`specs/raft_integrated.qnt`, `test/mbt-integrated.ts`, `test/negative-controls.test.ts`)
- **Scope:**
  - Author `specs/raft_integrated.qnt` (4 nodes: 3 voters + 1 joiner, semantic `LogEntry`, `DurabilityGate` with `persistOk`/`persistFail`, compaction, `InstallSnapshot`, `NoOp` election recovery, `crashAndRecover`, non-idempotent `appliedCmds`) with `CoreRaftSafetyInv`, `EffectAuthorizationInv`, `RecoveryEquivalenceInv`, `ClientAckDurabilityInv`, and 8 enforced non-vacuity observations.
  - Author `test/mbt-integrated.ts` replaying `specs/raft_integrated.qnt` directly against 4 real `RaftNode`s + fault-injectable `MemoryStorage` + `HistoryStateMachine` (both with and without `reset()`), with **zero** reconstructed RPCs and full state/effect projection.
  - Consolidate **NC-1..NC-6** in `test/negative-controls.test.ts` and wire `raft_integrated.qnt` + `mbt-integrated.ts` into `.github/workflows/verify.yml`.
- **Acceptance Criteria:**
  - `quint run specs/raft_integrated.qnt` passes with 0 invariant violations and 8/8 non-vacuity observations firing.
  - `test/mbt-integrated.ts` replays ≥ 100 traces with 0 diffs, 100% required action coverage (including `persistFail`, `compact`, `installSnapshot`, `reconfig`, `crashAndRecover`), and zero synthetic RPC fallbacks.
  - All 6 negative controls (**NC-1..NC-6**) fail cleanly against their injected faults in CI, keeping total `verify.yml` runtime under ~4 minutes.
