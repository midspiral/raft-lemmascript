// ═══════════════════════════════════════════════════════════════════════════
// Unbounded Recovery Equivalence Proofs for `raft-lemmascript` (Zero Axioms)
// Verified directly alongside `src/raft.dfy` via `lemmascript.json`.
//
// Proves Theorems 1-6 from `DESIGN_VERIFICATION.md` across arbitrary cluster
// sizes N >= 1, arbitrary logical log lengths L >= 0, and arbitrary abstract
// deterministic state machines `StateMachineSpec<S>`:
//   1. `logEntryEquals_iff_eq`, `logEntryPrefixEquals_iff_slice_eq`, and
//      `mergeLog_preserves_semantic_entries` (exact `term` + `EntryPayload`).
//   2. `extractIndexedCommands_concat` & `extractIndexedCommands_split`
//      (index-preserving command projection homomorphism) + `ApplyAll_concat`.
//   3. `effectiveConfig_matches_fold`, `FoldConfig_concat`, and
//      `hasValidConfigAfterPrefix_matches_fold` (connecting verified
//      `lastConfigOffsetInPrefix` / `hasValidConfigAfterPrefix` to left-fold).
//   4. `compaction_preserves_recovery_equivalence` + `live_compaction_corollary`
//      (for both original voters and joining nodes, requiring exact
//      `compactTo == snapshotAppliedIndex` and uncompacted bootstrap pinning).
//   5. `restart_preserves_recovery_equivalence` &
//      `applyOneEntry_preserves_AppliedMatchesLog` (both `snapshotIndex == 0`
//      reset path without `decode("")` and `snapshotIndex > 0` restore path).
//   6. `installSnapshot_preserves_recovery_equivalence` (separating installed
//      committed prefix `G[..lastIncludedIndex]` with explicit boundary-term
//      hypothesis from any retained uncommitted local tail `T`, plus safe
//      overwriting of a divergent tail via `mergeLog`).
// ═══════════════════════════════════════════════════════════════════════════

datatype IndexedCommand = IndexedCommand(index: int, command: string)

datatype ApplyStatus = Synced | RestorePending

datatype PhysicalState = PhysicalState(
  snapshotIndex: int,
  snapshotTerm: int,
  snapshotData: string,
  snapshotConfig: ClusterConfig,
  logSuffix: seq<LogEntry>
)

datatype StateMachineSpec<!S> = StateMachineSpec(
  init: S,
  applyCmd: (S, IndexedCommand) -> S,
  encode: S -> string,
  decode: string -> S
)

function EmptyConfig(): ClusterConfig {
  ClusterConfig([], [], false)
}

function ConfigFromPayload(p: EntryPayload): ClusterConfig
  requires p.config?
{
  ClusterConfig(p.oldMembers, p.newMembers, p.inJoint)
}

ghost predicate CodecRoundTripFor<S>(spec: StateMachineSpec<S>, s: S) {
  spec.decode(spec.encode(s)) == s
}

// ── 1. Semantic Equality & Merge Preservation (Theorem 1) ──────────────────

lemma stringArrayEquals_iff_eq(a: seq<string>, b: seq<string>)
  ensures stringArrayEquals(a, b) <==> a == b
{
  stringArrayEquals_ensures(a, b);
}

lemma entryPayloadEquals_iff_eq(a: EntryPayload, b: EntryPayload)
  ensures entryPayloadEquals(a, b) <==> a == b
{
  entryPayloadEquals_ensures(a, b);
  if a.config? && b.config? {
    stringArrayEquals_iff_eq(a.oldMembers, b.oldMembers);
    stringArrayEquals_iff_eq(a.newMembers, b.newMembers);
  }
}

lemma logEntryEquals_iff_eq(a: LogEntry, b: LogEntry)
  ensures logEntryEquals(a, b) <==> a == b
{
  logEntryEquals_ensures(a, b);
  entryPayloadEquals_iff_eq(a.payload, b.payload);
}

lemma logEntryPrefixEquals_iff_slice_eq(a: seq<LogEntry>, b: seq<LogEntry>, len: int)
  requires 0 <= len <= |a| && len <= |b|
  ensures (forall i: int :: 0 <= i < len ==> logEntryEquals(a[i], b[i])) <==> a[..len] == b[..len]
{
  forall i | 0 <= i < len
    ensures logEntryEquals(a[i], b[i]) <==> a[i] == b[i]
  {
    logEntryEquals_iff_eq(a[i], b[i]);
  }
}

lemma mergeLog_preserves_semantic_entries(
  log: seq<LogEntry>,
  prevLogIndex: int,
  entries: seq<LogEntry>
)
  requires 0 <= prevLogIndex <= |log|
  ensures var conflict := findFirstConflict(log, prevLogIndex, entries);
          var merged := mergeLog(log, prevLogIndex, entries);
          (conflict == |entries| ==> merged == log) &&
          (conflict < |entries| ==> merged == log[..(prevLogIndex + conflict)] + entries[conflict..])
{
  mergeLog_ensures(log, prevLogIndex, entries);
  var conflict := findFirstConflict(log, prevLogIndex, entries);
  var merged := mergeLog(log, prevLogIndex, entries);
  if conflict == |entries| {
    assert |merged| == |log|;
    assert forall i :: 0 <= i < |log| ==> merged[i] == log[i];
    assert merged == log;
  } else {
    var rhs := log[..(prevLogIndex + conflict)] + entries[conflict..];
    assert |merged| == |rhs|;
    forall i | 0 <= i < |rhs|
      ensures merged[i] == rhs[i]
    {
      if i < prevLogIndex + conflict {
        assert merged[i] == log[i];
      } else {
        var j := i - prevLogIndex;
        assert conflict <= j < |entries|;
        assert merged[prevLogIndex + j] == entries[j];
      }
    }
    assert merged == rhs;
  }
}

// ── 2. Index-Preserving Command Projection & ApplyAll (Theorem 2) ──────────

function ExtractIndexedCommands(entries: seq<LogEntry>, startIndex: int): seq<IndexedCommand>
  decreases |entries|
{
  if |entries| == 0 then
    []
  else
    var rest := ExtractIndexedCommands(entries[1..], startIndex + 1);
    if entries[0].payload.command? then
      [IndexedCommand(startIndex, entries[0].payload.command)] + rest
    else
      rest
}

function ApplyAll<S>(spec: StateMachineSpec<S>, state: S, cmds: seq<IndexedCommand>): S
  decreases |cmds|
{
  if |cmds| == 0 then
    state
  else
    ApplyAll(spec, spec.applyCmd(state, cmds[0]), cmds[1..])
}

lemma ApplyAll_concat<S>(
  spec: StateMachineSpec<S>,
  state: S,
  a: seq<IndexedCommand>,
  b: seq<IndexedCommand>
)
  ensures ApplyAll(spec, state, a + b) == ApplyAll(spec, ApplyAll(spec, state, a), b)
  decreases |a|
{
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    ApplyAll_concat(spec, spec.applyCmd(state, a[0]), a[1..], b);
  }
}

lemma extractIndexedCommands_concat(a: seq<LogEntry>, b: seq<LogEntry>, start: int)
  ensures ExtractIndexedCommands(concatLogs(a, b), start) ==
          ExtractIndexedCommands(a, start) + ExtractIndexedCommands(b, start + |a|)
  decreases |a|
{
  concatLogs_ensures(a, b);
  assert concatLogs(a, b) == a + b;
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    extractIndexedCommands_concat(a[1..], b, start + 1);
  }
}

lemma extractIndexedCommands_split(entries: seq<LogEntry>, start: int, k: int)
  requires 0 <= k <= |entries|
  ensures ExtractIndexedCommands(entries, start) ==
          ExtractIndexedCommands(entries[..k], start) + ExtractIndexedCommands(entries[k..], start + k)
{
  assert entries == entries[..k] + entries[k..];
  extractIndexedCommands_concat(entries[..k], entries[k..], start);
  assert concatLogs(entries[..k], entries[k..]) == entries;
}

lemma extractIndexedCommands_preserves_indices(cmd: string)
  ensures ExtractIndexedCommands([LogEntry(1, command(cmd))], 1) !=
          ExtractIndexedCommands([LogEntry(1, noop), LogEntry(1, command(cmd))], 1)
{
  var s1 := [LogEntry(1, command(cmd))];
  var s2 := [LogEntry(1, noop), LogEntry(1, command(cmd))];
  assert s1[1..] == [];
  assert s2[1..] == s1;
  assert ExtractIndexedCommands(s1, 1) == [IndexedCommand(1, cmd)] + ExtractIndexedCommands([], 2);
  assert ExtractIndexedCommands(s1, 2) == [IndexedCommand(2, cmd)] + ExtractIndexedCommands([], 3);
  var a := ExtractIndexedCommands(s1, 1);
  var b := ExtractIndexedCommands(s2, 1);
  assert a == [IndexedCommand(1, cmd)];
  assert b == [IndexedCommand(2, cmd)];
  assert a[0].index == 1 && b[0].index == 2;
}

// ── 3. Config Fold & Equivalence with Verified Prefix Lookup (Theorem 3) ───

function FoldConfig(base: ClusterConfig, entries: seq<LogEntry>): ClusterConfig
  decreases |entries|
{
  if |entries| == 0 then
    base
  else
    var next := if entries[0].payload.config? then ConfigFromPayload(entries[0].payload) else base;
    FoldConfig(next, entries[1..])
}

function EffectiveConfigAfterPrefix(
  snapshotConfig: ClusterConfig,
  logSuffix: seq<LogEntry>,
  count: int
): ClusterConfig
  requires 0 <= count <= |logSuffix|
{
  var off := lastConfigOffsetInPrefix(logSuffix, count);
  if off < 0 then snapshotConfig
  else ConfigFromPayload(logSuffix[off].payload)
}

function EffectiveConfig(snapshotConfig: ClusterConfig, logSuffix: seq<LogEntry>): ClusterConfig {
  EffectiveConfigAfterPrefix(snapshotConfig, logSuffix, |logSuffix|)
}

lemma FoldConfig_concat(base: ClusterConfig, a: seq<LogEntry>, b: seq<LogEntry>)
  ensures FoldConfig(base, concatLogs(a, b)) == FoldConfig(FoldConfig(base, a), b)
  decreases |a|
{
  concatLogs_ensures(a, b);
  assert concatLogs(a, b) == a + b;
  if |a| == 0 {
    assert a + b == b;
  } else {
    assert (a + b)[0] == a[0];
    assert (a + b)[1..] == a[1..] + b;
    var next := if a[0].payload.config? then ConfigFromPayload(a[0].payload) else base;
    FoldConfig_concat(next, a[1..], b);
  }
}

lemma FoldConfig_split(base: ClusterConfig, entries: seq<LogEntry>, k: int)
  requires 0 <= k <= |entries|
  ensures FoldConfig(base, entries) == FoldConfig(FoldConfig(base, entries[..k]), entries[k..])
{
  assert entries == entries[..k] + entries[k..];
  FoldConfig_concat(base, entries[..k], entries[k..]);
  assert concatLogs(entries[..k], entries[k..]) == entries;
}

lemma FoldConfig_no_configs(base: ClusterConfig, entries: seq<LogEntry>)
  requires forall j :: 0 <= j < |entries| ==> !entries[j].payload.config?
  ensures FoldConfig(base, entries) == base
  decreases |entries|
{
  if |entries| > 0 {
    assert !entries[0].payload.config?;
    FoldConfig_no_configs(base, entries[1..]);
  }
}

lemma FoldConfig_at_rightmost_config(base: ClusterConfig, entries: seq<LogEntry>, off: int)
  requires 0 <= off < |entries|
  requires entries[off].payload.config?
  requires forall j :: off < j < |entries| ==> !entries[j].payload.config?
  ensures FoldConfig(base, entries) == ConfigFromPayload(entries[off].payload)
{
  FoldConfig_split(base, entries, off);
  var tail := entries[off..];
  assert |tail| > 0 && tail[0] == entries[off];
  assert tail[0].payload.config?;
  var cfg := ConfigFromPayload(entries[off].payload);
  assert FoldConfig(FoldConfig(base, entries[..off]), tail) == FoldConfig(cfg, tail[1..]);
  forall j | 0 <= j < |tail[1..]|
    ensures !tail[1..][j].payload.config?
  {
    assert tail[1..][j] == entries[off + 1 + j];
  }
  FoldConfig_no_configs(cfg, tail[1..]);
}

lemma effectiveConfigAfterPrefix_matches_fold(
  base: ClusterConfig,
  log: seq<LogEntry>,
  count: int
)
  requires 0 <= count <= |log|
  ensures EffectiveConfigAfterPrefix(base, log, count) == FoldConfig(base, log[..count])
{
  var off := lastConfigOffsetInPrefix(log, count);
  var prefix := log[..count];
  if off < 0 {
    forall j | 0 <= j < |prefix|
      ensures !prefix[j].payload.config?
    {
      assert prefix[j] == log[j];
    }
    FoldConfig_no_configs(base, prefix);
  } else {
    assert 0 <= off < count == |prefix|;
    assert prefix[off] == log[off] && prefix[off].payload.config?;
    forall j | off < j < |prefix|
      ensures !prefix[j].payload.config?
    {
      assert prefix[j] == log[j];
    }
    FoldConfig_at_rightmost_config(base, prefix, off);
  }
}

lemma effectiveConfig_matches_fold(base: ClusterConfig, log: seq<LogEntry>)
  ensures EffectiveConfig(base, log) == FoldConfig(base, log)
{
  assert log[..|log|] == log;
  effectiveConfigAfterPrefix_matches_fold(base, log, |log|);
}

lemma effectiveConfig_concat(base: ClusterConfig, a: seq<LogEntry>, b: seq<LogEntry>)
  ensures EffectiveConfig(base, concatLogs(a, b)) == EffectiveConfig(EffectiveConfig(base, a), b)
{
  effectiveConfig_matches_fold(base, concatLogs(a, b));
  FoldConfig_concat(base, a, b);
  effectiveConfig_matches_fold(base, a);
  effectiveConfig_matches_fold(EffectiveConfig(base, a), b);
}

lemma hasValidConfigAfterPrefix_matches_fold(
  snapCfg: ClusterConfig,
  log: seq<LogEntry>,
  count: int
)
  requires 0 <= count <= |log|
  ensures hasValidConfigAfterPrefix(snapCfg, log, count) ==
          isValidVotingConfig(FoldConfig(snapCfg, log[..count]))
{
  hasValidConfigAfterPrefix_ensures(snapCfg, log, count);
  effectiveConfigAfterPrefix_matches_fold(snapCfg, log, count);
  var off := lastConfigOffsetInPrefix(log, count);
  if off >= 0 {
    isValidConfigPayload_ensures(log[off].payload);
    isValidVotingConfig_ensures(ConfigFromPayload(log[off].payload));
  }
}

lemma FoldConfig_ignores_base_when_config_present(
  base1: ClusterConfig,
  base2: ClusterConfig,
  entries: seq<LogEntry>
)
  requires lastConfigOffsetInPrefix(entries, |entries|) >= 0
  ensures FoldConfig(base1, entries) == FoldConfig(base2, entries)
{
  var off := lastConfigOffsetInPrefix(entries, |entries|);
  FoldConfig_at_rightmost_config(base1, entries, off);
  FoldConfig_at_rightmost_config(base2, entries, off);
}

// ── 4. Four-State Representation & Recovery Semantics ──────────────────────

predicate ValidBootstrapPair(clusterGenesisCfg: ClusterConfig, localBootstrapCfg: ClusterConfig) {
  isValidVotingConfig(clusterGenesisCfg) &&
  (localBootstrapCfg == clusterGenesisCfg || localBootstrapCfg == EmptyConfig())
}

predicate IsConfigured(phys: PhysicalState) {
  isValidVotingConfig(phys.snapshotConfig) ||
  lastConfigOffsetInPrefix(phys.logSuffix, |phys.logSuffix|) >= 0
}

ghost predicate RepresentsLogicalLog<S>(
  spec: StateMachineSpec<S>,
  phys: PhysicalState,
  L: seq<LogEntry>,
  commitIndex: int,
  clusterGenesisCfg: ClusterConfig,
  localBootstrapCfg: ClusterConfig
) {
  ValidBootstrapPair(clusterGenesisCfg, localBootstrapCfg) &&
  0 <= phys.snapshotIndex <= commitIndex <= |L| &&
  phys.logSuffix == L[phys.snapshotIndex..] &&
  (phys.snapshotIndex == 0 ==> phys.snapshotTerm == 0) &&
  (phys.snapshotIndex > 0 ==> phys.snapshotTerm == L[phys.snapshotIndex - 1].term) &&
  (phys.snapshotIndex == 0 ==> phys.snapshotData == "") &&
  (phys.snapshotIndex > 0 ==>
    spec.decode(phys.snapshotData) ==
      ApplyAll(spec, spec.init, ExtractIndexedCommands(L[..phys.snapshotIndex], 1))) &&
  (phys.snapshotIndex == 0 ==> phys.snapshotConfig == localBootstrapCfg) &&
  (phys.snapshotIndex > 0 ==>
    isValidVotingConfig(phys.snapshotConfig) &&
    phys.snapshotConfig == FoldConfig(clusterGenesisCfg, L[..phys.snapshotIndex])) &&
  (!IsConfigured(phys) ==>
    phys.snapshotIndex == 0 &&
    EffectiveConfig(phys.snapshotConfig, phys.logSuffix) == EmptyConfig()) &&
  (IsConfigured(phys) ==>
    EffectiveConfig(phys.snapshotConfig, phys.logSuffix) == FoldConfig(clusterGenesisCfg, L))
}

ghost predicate AppliedMatchesLog<S>(
  spec: StateMachineSpec<S>,
  phys: PhysicalState,
  L: seq<LogEntry>,
  commitIndex: int,
  lastApplied: int,
  applyStatus: ApplyStatus,
  appState: S
) {
  0 <= lastApplied <= commitIndex <= |L| &&
  applyStatus == (if lastApplied < phys.snapshotIndex then RestorePending else Synced) &&
  (applyStatus == Synced ==>
    appState == ApplyAll(spec, spec.init, ExtractIndexedCommands(L[..lastApplied], 1)))
}

function RecoverState<S>(spec: StateMachineSpec<S>, phys: PhysicalState, c: int): S
  requires 0 <= phys.snapshotIndex <= c <= phys.snapshotIndex + |phys.logSuffix|
{
  var base := if phys.snapshotIndex > 0 then spec.decode(phys.snapshotData) else spec.init;
  ApplyAll(
    spec,
    base,
    ExtractIndexedCommands(phys.logSuffix[..(c - phys.snapshotIndex)], phys.snapshotIndex + 1)
  )
}

lemma RecoverState_matches_logical_history<S>(
  spec: StateMachineSpec<S>,
  phys: PhysicalState,
  L: seq<LogEntry>,
  commitIndex: int,
  clusterGenesisCfg: ClusterConfig,
  localBootstrapCfg: ClusterConfig,
  c: int
)
  requires RepresentsLogicalLog(spec, phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg)
  requires phys.snapshotIndex <= c <= |L|
  ensures RecoverState(spec, phys, c) ==
          ApplyAll(spec, spec.init, ExtractIndexedCommands(L[..c], 1))
{
  var k := phys.snapshotIndex;
  assert phys.logSuffix == L[k..];
  assert phys.logSuffix[..(c - k)] == L[k..c];
  assert L[..c] == L[..k] + L[k..c];
  extractIndexedCommands_split(L[..c], 1, k);
  assert L[..c][..k] == L[..k];
  assert L[..c][k..] == L[k..c];
  ApplyAll_concat(
    spec,
    spec.init,
    ExtractIndexedCommands(L[..k], 1),
    ExtractIndexedCommands(L[k..c], k + 1)
  );
  if k == 0 {
    assert L[..0] == [];
    assert ExtractIndexedCommands(L[..0], 1) == [];
  } else {
    assert spec.decode(phys.snapshotData) ==
           ApplyAll(spec, spec.init, ExtractIndexedCommands(L[..k], 1));
  }
}

// ── 5. Compaction Preserves Recovery Equivalence (Theorem 4) ───────────────

function CompactPhysical(
  phys: PhysicalState,
  compactTo: int,
  newSnapshotData: string
): PhysicalState
  requires 0 <= phys.snapshotIndex <= compactTo <= phys.snapshotIndex + |phys.logSuffix|
  requires phys.snapshotTerm >= 0
{
  var count := compactTo - phys.snapshotIndex;
  PhysicalState(
    compactTo,
    snapTermAt(phys.snapshotIndex, phys.snapshotTerm, phys.logSuffix, compactTo),
    newSnapshotData,
    EffectiveConfigAfterPrefix(phys.snapshotConfig, phys.logSuffix, count),
    compactLogSuffix(phys.snapshotIndex, phys.logSuffix, compactTo)
  )
}

lemma compaction_preserves_recovery_equivalence<S>(
  spec: StateMachineSpec<S>,
  phys: PhysicalState,
  L: seq<LogEntry>,
  commitIndex: int,
  lastApplied: int,
  appState: S,
  snapshotAppliedIndex: int,
  compactTo: int,
  newSnapshotData: string,
  clusterGenesisCfg: ClusterConfig,
  localBootstrapCfg: ClusterConfig
)
  requires RepresentsLogicalLog(spec, phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg)
  requires phys.snapshotTerm >= 0
  requires AppliedMatchesLog(spec, phys, L, commitIndex, lastApplied, Synced, appState)
  requires snapshotAppliedIndex >= 0
  requires canCompactLog(
    phys.snapshotIndex,
    commitIndex,
    lastApplied,
    snapshotAppliedIndex,
    phys.snapshotConfig,
    phys.logSuffix,
    compactTo
  )
  // Exact snapshot-to-index correspondence: snapshotData was captured at snapshotAppliedIndex
  requires spec.decode(newSnapshotData) ==
           ApplyAll(spec, spec.init, ExtractIndexedCommands(L[..snapshotAppliedIndex], 1))
  ensures var phys' := CompactPhysical(phys, compactTo, newSnapshotData);
          RepresentsLogicalLog(spec, phys', L, commitIndex, clusterGenesisCfg, localBootstrapCfg) &&
          AppliedMatchesLog(spec, phys', L, commitIndex, lastApplied, Synced, appState) &&
          isValidVotingConfig(phys'.snapshotConfig) &&
          EffectiveConfig(phys'.snapshotConfig, phys'.logSuffix) ==
            EffectiveConfig(phys.snapshotConfig, phys.logSuffix) &&
          (forall c :: compactTo <= c <= commitIndex ==>
            RecoverState(spec, phys', c) == RecoverState(spec, phys, c) &&
            RecoverState(spec, phys', c) ==
              ApplyAll(spec, spec.init, ExtractIndexedCommands(L[..c], 1)))
{
  canCompactLog_ensures(
    phys.snapshotIndex,
    commitIndex,
    lastApplied,
    snapshotAppliedIndex,
    phys.snapshotConfig,
    phys.logSuffix,
    compactTo
  );
  assert compactTo > phys.snapshotIndex;
  assert compactTo <= commitIndex;
  assert compactTo <= lastApplied;
  assert compactTo == snapshotAppliedIndex;
  var count := compactTo - phys.snapshotIndex;
  assert 0 < count <= |phys.logSuffix|;
  assert hasValidConfigAfterPrefix(phys.snapshotConfig, phys.logSuffix, count);

  var phys' := CompactPhysical(phys, compactTo, newSnapshotData);

  // Suffix equality: compactLogSuffix drops exactly `count` entries
  compactLogSuffix_ensures(phys.snapshotIndex, phys.logSuffix, compactTo);
  assert phys'.logSuffix == phys.logSuffix[count..];
  assert phys'.logSuffix == L[compactTo..];

  // Snapshot boundary term matches L[compactTo - 1].term
  snapTermAt_ensures(phys.snapshotIndex, phys.snapshotTerm, phys.logSuffix, compactTo);
  assert phys'.snapshotTerm == phys.logSuffix[count - 1].term == L[compactTo - 1].term;

  // Snapshot config validity & equality to FoldConfig(clusterGenesisCfg, L[..compactTo])
  hasValidConfigAfterPrefix_matches_fold(phys.snapshotConfig, phys.logSuffix, count);
  effectiveConfigAfterPrefix_matches_fold(phys.snapshotConfig, phys.logSuffix, count);
  assert phys'.snapshotConfig == FoldConfig(phys.snapshotConfig, phys.logSuffix[..count]);
  assert isValidVotingConfig(phys'.snapshotConfig);

  assert phys.logSuffix[..count] == L[phys.snapshotIndex..compactTo];
  if phys.snapshotIndex == 0 {
    assert phys.snapshotConfig == localBootstrapCfg;
    assert phys.logSuffix[..count] == L[..compactTo];
    if localBootstrapCfg == clusterGenesisCfg {
      assert phys'.snapshotConfig == FoldConfig(clusterGenesisCfg, L[..compactTo]);
    } else {
      // Joining node (localBootstrapCfg == EmptyConfig): can only compact when prefix has a config!
      assert localBootstrapCfg == EmptyConfig();
      isValidVotingConfig_ensures(EmptyConfig());
      hasValidMembers_ensures([]);
      assert !isValidVotingConfig(EmptyConfig());
      var off := lastConfigOffsetInPrefix(phys.logSuffix, count);
      hasValidConfigAfterPrefix_ensures(phys.snapshotConfig, phys.logSuffix, count);
      assert off >= 0;
      assert lastConfigOffsetInPrefix(L[..compactTo], |L[..compactTo]|) >= 0 by {
        var prefix := L[..compactTo];
        assert prefix[off].payload.config?;
        assert lastConfigOffsetInPrefix(prefix, |prefix|) != -1;
      }
      FoldConfig_ignores_base_when_config_present(EmptyConfig(), clusterGenesisCfg, L[..compactTo]);
      assert phys'.snapshotConfig == FoldConfig(clusterGenesisCfg, L[..compactTo]);
    }
  } else {
    assert phys.snapshotConfig == FoldConfig(clusterGenesisCfg, L[..phys.snapshotIndex]);
    FoldConfig_split(clusterGenesisCfg, L[..compactTo], phys.snapshotIndex);
    assert L[..compactTo][..phys.snapshotIndex] == L[..phys.snapshotIndex];
    assert L[..compactTo][phys.snapshotIndex..] == L[phys.snapshotIndex..compactTo];
    assert phys'.snapshotConfig == FoldConfig(clusterGenesisCfg, L[..compactTo]);
  }

  // EffectiveConfig preservation across the full logical log L
  effectiveConfig_matches_fold(phys'.snapshotConfig, phys'.logSuffix);
  FoldConfig_split(clusterGenesisCfg, L, compactTo);
  assert EffectiveConfig(phys'.snapshotConfig, phys'.logSuffix) == FoldConfig(clusterGenesisCfg, L);

  // Also establish that phys was already configured (so EffectiveConfig(phys) == FoldConfig(genesis, L))
  if !IsConfigured(phys) {
    assert phys.snapshotIndex == 0;
    assert !isValidVotingConfig(phys.snapshotConfig);
    assert lastConfigOffsetInPrefix(phys.logSuffix, |phys.logSuffix|) == -1;
    var off := lastConfigOffsetInPrefix(phys.logSuffix, count);
    hasValidConfigAfterPrefix_ensures(phys.snapshotConfig, phys.logSuffix, count);
    assert off >= 0;
    assert phys.logSuffix[off].payload.config?;
    assert false; // contradiction: config at off < count <= |phys.logSuffix|
  }
  assert IsConfigured(phys);
  assert EffectiveConfig(phys.snapshotConfig, phys.logSuffix) == FoldConfig(clusterGenesisCfg, L);
  assert RepresentsLogicalLog(spec, phys', L, commitIndex, clusterGenesisCfg, localBootstrapCfg);

  // Recovery equivalence for every committed target c in [compactTo .. commitIndex]
  forall c | compactTo <= c <= commitIndex
    ensures RecoverState(spec, phys', c) == RecoverState(spec, phys, c) &&
            RecoverState(spec, phys', c) ==
              ApplyAll(spec, spec.init, ExtractIndexedCommands(L[..c], 1))
  {
    RecoverState_matches_logical_history(spec, phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg, c);
    RecoverState_matches_logical_history(spec, phys', L, commitIndex, clusterGenesisCfg, localBootstrapCfg, c);
  }
}

lemma live_compaction_corollary<S>(
  spec: StateMachineSpec<S>,
  phys: PhysicalState,
  L: seq<LogEntry>,
  commitIndex: int,
  lastApplied: int,
  appState: S,
  clusterGenesisCfg: ClusterConfig,
  localBootstrapCfg: ClusterConfig
)
  requires RepresentsLogicalLog(spec, phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg)
  requires phys.snapshotTerm >= 0
  requires AppliedMatchesLog(spec, phys, L, commitIndex, lastApplied, Synced, appState)
  requires CodecRoundTripFor(spec, appState)
  requires canCompactLog(
    phys.snapshotIndex,
    commitIndex,
    lastApplied,
    lastApplied,
    phys.snapshotConfig,
    phys.logSuffix,
    lastApplied
  )
  ensures var phys' := CompactPhysical(phys, lastApplied, spec.encode(appState));
          RepresentsLogicalLog(spec, phys', L, commitIndex, clusterGenesisCfg, localBootstrapCfg) &&
          (forall c :: lastApplied <= c <= commitIndex ==>
            RecoverState(spec, phys', c) == RecoverState(spec, phys, c))
{
  compaction_preserves_recovery_equivalence(
    spec,
    phys,
    L,
    commitIndex,
    lastApplied,
    appState,
    lastApplied,
    lastApplied,
    spec.encode(appState),
    clusterGenesisCfg,
    localBootstrapCfg
  );
}

// ── 6. Restart & Step-by-Step Apply Equivalence (Theorem 5) ────────────────

function ApplyOneEntry<S>(spec: StateMachineSpec<S>, state: S, index: int, entry: LogEntry): S {
  if entry.payload.command? then
    spec.applyCmd(state, IndexedCommand(index, entry.payload.command))
  else
    state
}

function ApplyEntriesSequentially<S>(
  spec: StateMachineSpec<S>,
  state: S,
  entries: seq<LogEntry>,
  startIndex: int
): S
  decreases |entries|
{
  if |entries| == 0 then
    state
  else
    ApplyEntriesSequentially(
      spec,
      ApplyOneEntry(spec, state, startIndex, entries[0]),
      entries[1..],
      startIndex + 1
    )
}

lemma sequential_apply_equals_batch_apply<S>(
  spec: StateMachineSpec<S>,
  state: S,
  entries: seq<LogEntry>,
  startIndex: int
)
  ensures ApplyEntriesSequentially(spec, state, entries, startIndex) ==
          ApplyAll(spec, state, ExtractIndexedCommands(entries, startIndex))
  decreases |entries|
{
  if |entries| > 0 {
    var s1 := ApplyOneEntry(spec, state, startIndex, entries[0]);
    sequential_apply_equals_batch_apply(spec, s1, entries[1..], startIndex + 1);
    if entries[0].payload.command? {
      var ic := IndexedCommand(startIndex, entries[0].payload.command);
      var cmds := ExtractIndexedCommands(entries, startIndex);
      assert cmds[0] == ic;
      assert cmds[1..] == ExtractIndexedCommands(entries[1..], startIndex + 1);
    } else {
      assert s1 == state;
      assert ExtractIndexedCommands(entries, startIndex) ==
             ExtractIndexedCommands(entries[1..], startIndex + 1);
    }
  }
}

lemma sequential_replay_equals_RecoverState<S>(
  spec: StateMachineSpec<S>,
  phys: PhysicalState,
  c: int
)
  requires 0 <= phys.snapshotIndex <= c <= phys.snapshotIndex + |phys.logSuffix|
  ensures var base := if phys.snapshotIndex > 0 then spec.decode(phys.snapshotData) else spec.init;
          ApplyEntriesSequentially(
            spec,
            base,
            phys.logSuffix[..(c - phys.snapshotIndex)],
            phys.snapshotIndex + 1
          ) == RecoverState(spec, phys, c)
{
  var base := if phys.snapshotIndex > 0 then spec.decode(phys.snapshotData) else spec.init;
  sequential_apply_equals_batch_apply(
    spec,
    base,
    phys.logSuffix[..(c - phys.snapshotIndex)],
    phys.snapshotIndex + 1
  );
}

lemma applyOneEntry_preserves_AppliedMatchesLog<S>(
  spec: StateMachineSpec<S>,
  phys: PhysicalState,
  L: seq<LogEntry>,
  commitIndex: int,
  lastApplied: int,
  appState: S,
  clusterGenesisCfg: ClusterConfig,
  localBootstrapCfg: ClusterConfig
)
  requires RepresentsLogicalLog(spec, phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg)
  requires AppliedMatchesLog(spec, phys, L, commitIndex, lastApplied, Synced, appState)
  requires lastApplied < commitIndex
  ensures var nextIdx := lastApplied + 1;
          var entry := phys.logSuffix[lastApplied - phys.snapshotIndex];
          var nextState := ApplyOneEntry(spec, appState, nextIdx, entry);
          AppliedMatchesLog(spec, phys, L, commitIndex, nextIdx, Synced, nextState)
{
  var nextIdx := lastApplied + 1;
  var entry := phys.logSuffix[lastApplied - phys.snapshotIndex];
  assert entry == L[lastApplied];
  assert L[..nextIdx] == L[..lastApplied] + [entry];
  extractIndexedCommands_split(L[..nextIdx], 1, lastApplied);
  assert L[..nextIdx][..lastApplied] == L[..lastApplied];
  assert L[..nextIdx][lastApplied..] == [entry];
  ApplyAll_concat(
    spec,
    spec.init,
    ExtractIndexedCommands(L[..lastApplied], 1),
    ExtractIndexedCommands([entry], nextIdx)
  );
  if entry.payload.command? {
    assert ExtractIndexedCommands([entry], nextIdx) == [IndexedCommand(nextIdx, entry.payload.command)];
  } else {
    assert ExtractIndexedCommands([entry], nextIdx) == [];
  }
}

lemma restart_preserves_recovery_equivalence<S>(
  spec: StateMachineSpec<S>,
  phys: PhysicalState,
  L: seq<LogEntry>,
  commitIndex: int,
  clusterGenesisCfg: ClusterConfig,
  localBootstrapCfg: ClusterConfig,
  c: int
)
  requires RepresentsLogicalLog(spec, phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg)
  requires phys.snapshotIndex <= c <= commitIndex
  requires CodecRoundTripFor(spec, spec.init)
  ensures var initBase := if phys.snapshotIndex > 0 then spec.decode(phys.snapshotData) else spec.decode(spec.encode(spec.init));
          AppliedMatchesLog(spec, phys, L, commitIndex, phys.snapshotIndex, Synced, initBase) &&
          // If snapshotIndex > 0, before restoration the node is cleanly in RestorePending
          (phys.snapshotIndex > 0 ==>
            AppliedMatchesLog(spec, phys, L, commitIndex, 0, RestorePending, spec.init)) &&
          // Replaying suffix entries through c recovers the exact logical history L[..c]
          RecoverState(spec, phys, c) ==
            ApplyAll(spec, spec.init, ExtractIndexedCommands(L[..c], 1)) &&
          // And effective membership is identically recovered
          (IsConfigured(phys) ==>
            EffectiveConfig(phys.snapshotConfig, phys.logSuffix) == FoldConfig(clusterGenesisCfg, L)) &&
          (!IsConfigured(phys) ==>
            EffectiveConfig(phys.snapshotConfig, phys.logSuffix) == EmptyConfig())
{
  var initBase := if phys.snapshotIndex > 0 then spec.decode(phys.snapshotData) else spec.decode(spec.encode(spec.init));
  if phys.snapshotIndex == 0 {
    assert initBase == spec.init;
    assert L[..0] == [];
    assert ExtractIndexedCommands(L[..0], 1) == [];
  }
  RecoverState_matches_logical_history(spec, phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg, c);
}

// ── 7. InstallSnapshot Preserves Recovery Equivalence (Theorem 6) ──────────

lemma installSnapshot_preserves_recovery_equivalence<S>(
  spec: StateMachineSpec<S>,
  phys: PhysicalState,
  L: seq<LogEntry>,
  currentTerm: int,
  commitIndex: int,
  lastApplied: int,
  oldAppState: S,
  G: seq<LogEntry>,
  reqTerm: int,
  lastIncludedIndex: int,
  lastIncludedTerm: int,
  snapData: string,
  snapConfig: ClusterConfig,
  clusterGenesisCfg: ClusterConfig,
  localBootstrapCfg: ClusterConfig
)
  requires RepresentsLogicalLog(spec, phys, L, commitIndex, clusterGenesisCfg, localBootstrapCfg)
  requires currentTerm >= 0 && reqTerm >= 0
  requires 0 <= lastApplied <= commitIndex
  // Incoming snapshot accurately represents committed prefix G[..lastIncludedIndex]
  // with explicit boundary-term hypothesis `lastIncludedTerm == G[lastIncludedIndex - 1].term`
  requires 1 <= lastIncludedIndex <= |G|
  requires lastIncludedTerm == G[lastIncludedIndex - 1].term
  requires canAcceptSnapshot(currentTerm, reqTerm, phys.snapshotIndex, commitIndex, lastIncludedIndex, snapConfig)
  requires snapConfig == FoldConfig(clusterGenesisCfg, G[..lastIncludedIndex])
  requires spec.decode(snapData) ==
           ApplyAll(spec, spec.init, ExtractIndexedCommands(G[..lastIncludedIndex], 1))
  ensures var T := installSnapshotSuffix(phys.snapshotIndex, phys.logSuffix, lastIncludedIndex, lastIncludedTerm);
          var L' := concatLogs(G[..lastIncludedIndex], T);
          var phys' := PhysicalState(lastIncludedIndex, lastIncludedTerm, snapData, snapConfig, T);
          // 1. Representation holds unconditionally (including unconfigured joiners!)
          RepresentsLogicalLog(spec, phys', L', lastIncludedIndex, clusterGenesisCfg, localBootstrapCfg) &&
          // 2. Before restore: cleanly in RestorePending; after restore: Synced at lastIncludedIndex
          AppliedMatchesLog(spec, phys', L', lastIncludedIndex, lastApplied, RestorePending, oldAppState) &&
          AppliedMatchesLog(spec, phys', L', lastIncludedIndex, lastIncludedIndex, Synced, spec.decode(snapData)) &&
          // 3. Committed-prefix recovery equivalence
          RecoverState(spec, phys', lastIncludedIndex) ==
            ApplyAll(spec, spec.init, ExtractIndexedCommands(G[..lastIncludedIndex], 1)) &&
          // 4. Retained-tail semantics (uncommitted tail T; membership & future recovery over L')
          EffectiveConfig(phys'.snapshotConfig, T) == FoldConfig(clusterGenesisCfg, L') &&
          (forall c :: lastIncludedIndex <= c <= |L'| ==>
            RecoverState(spec, phys', c) ==
              ApplyAll(spec, spec.init, ExtractIndexedCommands(L'[..c], 1)))
{
  canAcceptSnapshot_ensures(currentTerm, reqTerm, phys.snapshotIndex, commitIndex, lastIncludedIndex, snapConfig);
  assert lastIncludedIndex > phys.snapshotIndex;
  assert lastIncludedIndex > commitIndex;
  assert lastApplied <= commitIndex < lastIncludedIndex;
  assert isValidVotingConfig(snapConfig);

  var T := installSnapshotSuffix(phys.snapshotIndex, phys.logSuffix, lastIncludedIndex, lastIncludedTerm);
  installSnapshotSuffix_ensures(phys.snapshotIndex, phys.logSuffix, lastIncludedIndex, lastIncludedTerm);

  var prefixG := G[..lastIncludedIndex];
  var L' := concatLogs(prefixG, T);
  concatLogs_ensures(prefixG, T);
  assert L' == prefixG + T;
  assert L'[..lastIncludedIndex] == prefixG;
  assert L'[lastIncludedIndex..] == T;
  assert L'[lastIncludedIndex - 1] == G[lastIncludedIndex - 1];

  var phys' := PhysicalState(lastIncludedIndex, lastIncludedTerm, snapData, snapConfig, T);
  assert IsConfigured(phys');

  // EffectiveConfig(snapConfig, T) == FoldConfig(clusterGenesisCfg, L')
  effectiveConfig_matches_fold(snapConfig, T);
  FoldConfig_concat(clusterGenesisCfg, prefixG, T);
  assert EffectiveConfig(phys'.snapshotConfig, T) == FoldConfig(clusterGenesisCfg, L');

  assert RepresentsLogicalLog(spec, phys', L', lastIncludedIndex, clusterGenesisCfg, localBootstrapCfg);

  // Committed-prefix & arbitrary L'[..c] recovery equivalence
  RecoverState_matches_logical_history(
    spec, phys', L', lastIncludedIndex, clusterGenesisCfg, localBootstrapCfg, lastIncludedIndex
  );
  forall c | lastIncludedIndex <= c <= |L'|
    ensures RecoverState(spec, phys', c) ==
            ApplyAll(spec, spec.init, ExtractIndexedCommands(L'[..c], 1))
  {
    RecoverState_matches_logical_history(
      spec, phys', L', lastIncludedIndex, clusterGenesisCfg, localBootstrapCfg, c
    );
  }
}

lemma installSnapshot_then_mergeLog_preserves_RepresentsLogicalLog<S>(
  spec: StateMachineSpec<S>,
  phys': PhysicalState,
  G: seq<LogEntry>,
  leaderTail: seq<LogEntry>,
  clusterGenesisCfg: ClusterConfig,
  localBootstrapCfg: ClusterConfig
)
  requires phys'.snapshotIndex > 0
  requires phys'.snapshotIndex <= |G|
  requires RepresentsLogicalLog(
    spec,
    phys',
    concatLogs(G[..phys'.snapshotIndex], phys'.logSuffix),
    phys'.snapshotIndex,
    clusterGenesisCfg,
    localBootstrapCfg
  )
  ensures var merged := mergeLog(phys'.logSuffix, 0, leaderTail);
          var L'' := concatLogs(G[..phys'.snapshotIndex], merged);
          var phys'' := phys'.(logSuffix := merged);
          RepresentsLogicalLog(spec, phys'', L'', phys'.snapshotIndex, clusterGenesisCfg, localBootstrapCfg) &&
          EffectiveConfig(phys''.snapshotConfig, merged) == FoldConfig(clusterGenesisCfg, L'') &&
          RecoverState(spec, phys'', phys'.snapshotIndex) ==
            ApplyAll(spec, spec.init, ExtractIndexedCommands(G[..phys'.snapshotIndex], 1))
{
  var k := phys'.snapshotIndex;
  var prefixG := G[..k];
  var merged := mergeLog(phys'.logSuffix, 0, leaderTail);
  mergeLog_preserves_semantic_entries(phys'.logSuffix, 0, leaderTail);
  var L'' := concatLogs(prefixG, merged);
  concatLogs_ensures(prefixG, merged);
  assert L'' == prefixG + merged;
  assert L''[..k] == prefixG;
  assert L''[k..] == merged;

  var L1 := concatLogs(prefixG, phys'.logSuffix);
  concatLogs_ensures(prefixG, phys'.logSuffix);
  assert L1[..k] == prefixG;
  assert L''[k - 1] == L1[k - 1];

  var phys'' := phys'.(logSuffix := merged);
  effectiveConfig_matches_fold(phys''.snapshotConfig, merged);
  FoldConfig_concat(clusterGenesisCfg, prefixG, merged);
  assert EffectiveConfig(phys''.snapshotConfig, merged) == FoldConfig(clusterGenesisCfg, L'');
  assert RepresentsLogicalLog(spec, phys'', L'', k, clusterGenesisCfg, localBootstrapCfg);
  RecoverState_matches_logical_history(spec, phys'', L'', k, clusterGenesisCfg, localBootstrapCfg, k);
}

// ── 8. Non-Vacuity Instantiation (Witnesses Satisfiability of Hypotheses) ──

function EncodeInt3(s: int): string {
  if s == 0 then "0" else if s == 3 then "3" else "other"
}

function DecodeInt3(d: string): int {
  if d == "0" then 0 else if d == "3" then 3 else 1
}

lemma recovery_theorems_non_vacuous()
  ensures exists genesis: ClusterConfig :: isValidVotingConfig(genesis)
{
  var genesis := ClusterConfig(["s1", "s2", "s3"], ["s1", "s2", "s3"], false);
  hasValidMembers_ensures(["s1", "s2", "s3"]);
  isValidVotingConfig_ensures(genesis);
  assert isValidVotingConfig(genesis);

  var spec: StateMachineSpec<int> := StateMachineSpec(
    0,
    (s: int, ic: IndexedCommand) => s + ic.index,
    EncodeInt3,
    DecodeInt3
  );
  assert CodecRoundTripFor(spec, 0);
  assert CodecRoundTripFor(spec, 3);

  // 1. Exercise Theorem 5 (restart) & Theorem 4 (live compaction) on a joiner with [NoOp, Config(genesis), Command("A")]
  var L := [
    LogEntry(1, noop),
    LogEntry(1, config(["s1", "s2", "s3"], ["s1", "s2", "s3"], false)),
    LogEntry(1, command("A"))
  ];
  var phys := PhysicalState(0, 0, "", EmptyConfig(), L);
  effectiveConfig_matches_fold(EmptyConfig(), L);
  assert lastConfigOffsetInPrefix(L, |L|) == 1;
  FoldConfig_ignores_base_when_config_present(EmptyConfig(), genesis, L);
  assert RepresentsLogicalLog(spec, phys, L, 3, genesis, EmptyConfig());
  restart_preserves_recovery_equivalence(spec, phys, L, 3, genesis, EmptyConfig(), 3);

  assert ExtractIndexedCommands(L[..3], 1) == [IndexedCommand(3, "A")] by {
    assert L[..3] == L;
    assert L[1..] == [L[1], L[2]];
    assert L[1..][1..] == [L[2]];
    assert L[1..][1..][1..] == [];
  }
  assert AppliedMatchesLog(spec, phys, L, 3, 3, Synced, 3);
  hasValidConfigAfterPrefix_ensures(EmptyConfig(), L, 3);
  isValidConfigPayload_ensures(L[1].payload);
  canCompactLog_ensures(0, 3, 3, 3, EmptyConfig(), L, 3);
  assert canCompactLog(0, 3, 3, 3, EmptyConfig(), L, 3);
  live_compaction_corollary(spec, phys, L, 3, 3, 3, genesis, EmptyConfig());

  // 2. Exercise Theorem 6 (InstallSnapshot) on an unconfigured joiner receiving a [NoOp] snapshot with snapConfig == genesis
  var emptyJoiner := PhysicalState(0, 0, "", EmptyConfig(), []);
  assert !IsConfigured(emptyJoiner) by {
    isValidVotingConfig_ensures(EmptyConfig());
    hasValidMembers_ensures([]);
  }
  assert RepresentsLogicalLog(spec, emptyJoiner, [], 0, genesis, EmptyConfig());
  var G := [LogEntry(1, noop)];
  assert G[..1] == G;
  assert ExtractIndexedCommands(G, 1) == [];
  canAcceptSnapshot_ensures(0, 1, 0, 0, 1, genesis);
  assert canAcceptSnapshot(0, 1, 0, 0, 1, genesis);
  installSnapshot_preserves_recovery_equivalence(
    spec, emptyJoiner, [], 0, 0, 0, 0, G, 1, 1, 1, "0", genesis, genesis, EmptyConfig()
  );
}
