//@ backend dafny

// ═══════════════════════════════════════════════════════════════
// Raft — Verified Unbounded Consensus Core (Raft Paper Section 5)
//
// Proved in LemmaScript (Dafny) for ALL cluster sizes N >= 1,
// ALL log lengths L >= 0, and ALL terms T >= 0; exported to Quint
// via `lemmascript-quint`:
//
//   1. Log indexing, term lookup & monotonicity (`lastLogIndex`,
//      `lastLogTerm`, `termAt`, `isTermMonotonic`).
//   2. Unbounded Quorum & Constructive Quorum Intersection
//      (`isQuorum`, `countVotes`, `countReplicatedAt`,
//      `findQuorumOverlap`): proves any two majorities of ANY
//      cluster size N >= 1 share at least one voting node.
//   3. Election Safety & Log Up-To-Date Guard (`isLogUpToDate`,
//      `canGrantVote`).
//   4. Log Matching & Safe AppendEntries Reconciliation
//      (`prevLogMatches`, `canAcceptAppend`, `findFirstConflict`,
//      `takePrefix`, `sliceFrom`, `mergeLog`): never truncates
//      already-matching suffixes on reordered RPCs.
//   5. Raft Figure 8 Commit Rule (`canCommitIndex`,
//      `computeCommitIndex`, `advanceFollowerCommit`): only
//      commits entries from the leader's currentTerm replicated
//      to a majority; dropping that single conjunct lets
//      `lemmascript-quint mutate` rediscover Raft Figure 8.
// ═══════════════════════════════════════════════════════════════

export type Role = "follower" | "candidate" | "leader";
export type GatePhase = "ready" | "awaiting_persist" | "halted";
export type ApplyStatus = "synced" | "restore_pending";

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

export interface DurableState {
  currentTerm: number;
  votedFor: string;
  snapshotIndex: number;
  snapshotTerm: number;
  snapshotData: string;
  snapshotConfig: ClusterConfig;
  log: LogEntry[];
}

export interface IndexedCommand {
  index: number;
  command: string;
}

// ── 0. Semantic equality & unique voting membership validation ─

//@ inline-ensures
export function stringArrayEqualsFrom(a: string[], b: string[], idx: number): boolean {
  //@ verify
  //@ contract Suffix string-array equality from idx.
  //@ requires a.length === b.length && 0 <= idx && idx <= a.length
  //@ decreases a.length - idx
  //@ ensures \result === forall(i, idx <= i && i < a.length ==> a[i] === b[i])
  if (idx === a.length) return true;
  if (a[idx] !== b[idx]) return false;
  return stringArrayEqualsFrom(a, b, idx + 1);
}

//@ inline-ensures
export function stringArrayEquals(a: string[], b: string[]): boolean {
  //@ verify
  //@ contract Exact element-wise equality on string arrays.
  //@ ensures \result === (a.length === b.length && forall(i, 0 <= i && i < a.length ==> a[i] === b[i]))
  if (a.length !== b.length) return false;
  return stringArrayEqualsFrom(a, b, 0);
}

//@ inline-ensures
export function entryPayloadEquals(a: EntryPayload, b: EntryPayload): boolean {
  //@ verify
  //@ contract Structural equality on semantic EntryPayload variants (command, config, noop).
  //@ ensures \result === ((a.tag === "noop" && b.tag === "noop") || (a.tag === "command" && b.tag === "command" && a.command === b.command) || (a.tag === "config" && b.tag === "config" && a.inJoint === b.inJoint && stringArrayEquals(a.oldMembers, b.oldMembers) && stringArrayEquals(a.newMembers, b.newMembers)))
  if (a.tag === "noop" && b.tag === "noop") return true;
  if (a.tag === "command" && b.tag === "command") return a.command === b.command;
  if (a.tag === "config" && b.tag === "config") {
    return (
      a.inJoint === b.inJoint &&
      stringArrayEquals(a.oldMembers, b.oldMembers) &&
      stringArrayEquals(a.newMembers, b.newMembers)
    );
  }
  return false;
}

//@ inline-ensures
export function logEntryEquals(a: LogEntry, b: LogEntry): boolean {
  //@ verify
  //@ contract Exact semantic equality on LogEntry (term and EntryPayload).
  //@ ensures \result === (a.term === b.term && entryPayloadEquals(a.payload, b.payload))
  return a.term === b.term && entryPayloadEquals(a.payload, b.payload);
}

//@ inline-ensures
export function clusterConfigEquals(a: ClusterConfig, b: ClusterConfig): boolean {
  //@ verify
  //@ contract Structural equality on ClusterConfig.
  //@ ensures \result === (a.inJoint === b.inJoint && stringArrayEquals(a.oldMembers, b.oldMembers) && stringArrayEquals(a.newMembers, b.newMembers))
  return (
    a.inJoint === b.inJoint &&
    stringArrayEquals(a.oldMembers, b.oldMembers) &&
    stringArrayEquals(a.newMembers, b.newMembers)
  );
}

//@ inline-ensures
export function logsEqualInRange(a: LogEntry[], b: LogEntry[], lo: number, hi: number): boolean {
  //@ verify
  //@ contract Divide-and-conquer semantic log equality over [lo..hi-1] (O(log n) stack depth).
  //@ requires a.length === b.length && 0 <= lo && lo <= hi && hi <= a.length
  //@ decreases hi - lo
  //@ ensures \result === forall(i, lo <= i && i < hi ==> logEntryEquals(a[i], b[i]))
  if (lo === hi) return true;
  if (hi - lo === 1) return logEntryEquals(a[lo], b[lo]);
  const mid = lo + Math.floor((hi - lo) / 2);
  if (!logsEqualInRange(a, b, lo, mid)) return false;
  return logsEqualInRange(a, b, mid, hi);
}

//@ inline-ensures
export function logsEqual(a: LogEntry[], b: LogEntry[]): boolean {
  //@ verify
  //@ contract Exact semantic equality on log arrays (O(log n) stack depth).
  //@ ensures \result === (a.length === b.length && forall(i, 0 <= i && i < a.length ==> logEntryEquals(a[i], b[i])))
  if (a.length !== b.length) return false;
  return logsEqualInRange(a, b, 0, a.length);
}

//@ inline-ensures
export function durableEquals(a: DurableState, b: DurableState): boolean {
  //@ verify
  //@ contract Exact structural equality on DurableState (distinguishes Path 2A immediate release from Path 2B persisted release).
  //@ ensures \result === (a.currentTerm === b.currentTerm && a.votedFor === b.votedFor && a.snapshotIndex === b.snapshotIndex && a.snapshotTerm === b.snapshotTerm && a.snapshotData === b.snapshotData && clusterConfigEquals(a.snapshotConfig, b.snapshotConfig) && logsEqual(a.log, b.log))
  return (
    a.currentTerm === b.currentTerm &&
    a.votedFor === b.votedFor &&
    a.snapshotIndex === b.snapshotIndex &&
    a.snapshotTerm === b.snapshotTerm &&
    a.snapshotData === b.snapshotData &&
    clusterConfigEquals(a.snapshotConfig, b.snapshotConfig) &&
    logsEqual(a.log, b.log)
  );
}

//@ inline-ensures
export function memberAbsentFrom(members: string[], target: string, idx: number): boolean {
  //@ verify
  //@ contract True iff target does not occur in members[idx..members.length-1].
  //@ requires 0 <= idx && idx <= members.length
  //@ decreases members.length - idx
  //@ ensures \result === forall(j, idx <= j && j < members.length ==> members[j] !== target)
  if (idx === members.length) return true;
  if (members[idx] === target) return false;
  return memberAbsentFrom(members, target, idx + 1);
}

//@ inline-ensures
export function membersValidFrom(members: string[], idx: number): boolean {
  //@ verify
  //@ contract True iff every member in members[idx..] is non-empty and pairwise distinct.
  //@ requires 0 <= idx && idx <= members.length
  //@ decreases members.length - idx
  //@ ensures \result === (forall(a, idx <= a && a < members.length ==> members[a] !== "") && forall(a, idx <= a && a < members.length ==> forall(b, a < b && b < members.length ==> members[a] !== members[b])))
  if (idx === members.length) return true;
  if (members[idx] === "") return false;
  if (!memberAbsentFrom(members, members[idx], idx + 1)) return false;
  return membersValidFrom(members, idx + 1);
}

export function hasValidMembers(members: string[]): boolean {
  //@ verify
  //@ contract Valid voting member list: non-empty, no blank IDs, and pairwise distinct (no duplicate voters).
  //@ ensures \result === (members.length >= 1 && forall(i, 0 <= i && i < members.length ==> members[i] !== "") && forall(i, 0 <= i && i < members.length ==> forall(j, i < j && j < members.length ==> members[i] !== members[j])))
  return members.length >= 1 && membersValidFrom(members, 0);
}

export function isValidVotingConfig(cfg: ClusterConfig): boolean {
  //@ verify
  //@ contract Valid ClusterConfig: oldMembers is a valid non-empty unique voter set, and when inJoint is true newMembers is too.
  //@ ensures \result === (hasValidMembers(cfg.oldMembers) && (!cfg.inJoint || hasValidMembers(cfg.newMembers)))
  return hasValidMembers(cfg.oldMembers) && (!cfg.inJoint || hasValidMembers(cfg.newMembers));
}

export function isValidConfigPayload(p: EntryPayload): boolean {
  //@ verify
  //@ contract True iff EntryPayload is a config entry carrying valid non-empty unique voting member lists.
  //@ ensures \result === (p.tag === "config" && hasValidMembers(p.oldMembers) && (!p.inJoint || hasValidMembers(p.newMembers)))
  return p.tag === "config" && hasValidMembers(p.oldMembers) && (!p.inJoint || hasValidMembers(p.newMembers));
}

//@ inline-ensures
export function lastConfigOffsetInRange(log: LogEntry[], lo: number, hi: number): number {
  //@ verify
  //@ contract Right-first divide-and-conquer search in log[lo..hi-1] for the rightmost config entry offset, or -1 if none exists (O(log n) stack depth).
  //@ requires 0 <= lo && lo <= hi && hi <= log.length
  //@ decreases hi - lo
  //@ ensures \result === -1 || (lo <= \result && \result < hi)
  //@ ensures \result >= 0 ==> log[\result].payload.tag === "config"
  //@ ensures \result >= 0 ==> forall(j, \result < j && j < hi ==> log[j].payload.tag !== "config")
  //@ ensures \result === -1 ==> forall(j, lo <= j && j < hi ==> log[j].payload.tag !== "config")
  if (lo === hi) return -1;
  if (hi - lo === 1) return log[lo].payload.tag === "config" ? lo : -1;
  const mid = lo + Math.floor((hi - lo) / 2);
  const right = lastConfigOffsetInRange(log, mid, hi);
  if (right >= 0) return right;
  return lastConfigOffsetInRange(log, lo, mid);
}

//@ inline-ensures
export function lastConfigOffsetInPrefix(log: LogEntry[], count: number): number {
  //@ verify
  //@ contract Rightmost config entry offset in log[0..count-1], or -1 if the prefix contains no config entries.
  //@ requires 0 <= count && count <= log.length
  //@ ensures \result === -1 || (0 <= \result && \result < count)
  //@ ensures \result >= 0 ==> log[\result].payload.tag === "config"
  //@ ensures \result >= 0 ==> forall(j, \result < j && j < count ==> log[j].payload.tag !== "config")
  //@ ensures \result === -1 ==> forall(j, 0 <= j && j < count ==> log[j].payload.tag !== "config")
  return lastConfigOffsetInRange(log, 0, count);
}

export function hasValidConfigAfterPrefix(
  snapshotConfig: ClusterConfig,
  log: LogEntry[],
  count: number,
): boolean {
  //@ verify
  //@ contract True iff the effective membership after folding log[0..count-1] from snapshotConfig is a valid non-empty unique voting configuration.
  //@ requires 0 <= count && count <= log.length
  //@ ensures \result === (lastConfigOffsetInPrefix(log, count) < 0 ? isValidVotingConfig(snapshotConfig) : isValidConfigPayload(log[lastConfigOffsetInPrefix(log, count)].payload))
  const idx = lastConfigOffsetInPrefix(log, count);
  if (idx < 0) return isValidVotingConfig(snapshotConfig);
  return isValidConfigPayload(log[idx].payload);
}

// ── 1. Log indexing & term inspection (1-based Raft indices) ──

export function lastLogIndex(log: LogEntry[]): number {
  //@ verify
  //@ contract 1-based index of the last log entry (0 when the log is empty).
  //@ ensures \result === log.length
  return log.length;
}

export function lastLogTerm(log: LogEntry[]): number {
  //@ verify
  //@ contract Term of the last log entry, or 0 when the log is empty.
  //@ ensures \result === (log.length === 0 ? 0 : log[log.length - 1].term)
  return log.length === 0 ? 0 : log[log.length - 1].term;
}

export function termAt(log: LogEntry[], index: number): number {
  //@ verify
  //@ contract 1-based Raft term lookup: returns 0 at sentinel index 0, the entry term when 1 <= index <= log.length, and -1 when out of range.
  //@ ensures \result === (index === 0 ? 0 : (1 <= index && index <= log.length ? log[index - 1].term : -1))
  if (index === 0) return 0;
  if (1 <= index && index <= log.length) return log[index - 1].term;
  return -1;
}

export function isTermMonotonic(log: LogEntry[]): boolean {
  //@ verify
  //@ contract Log term monotonicity: entry terms never decrease along the log.
  //@ ensures \result === forall(i, 0 <= i && i + 1 < log.length ==> log[i].term <= log[i + 1].term)
  for (let i = 0; i + 1 < log.length; i++) {
    //@ invariant 0 <= i && i <= log.length
    //@ invariant forall(j, 0 <= j && j < i && j + 1 < log.length ==> log[j].term <= log[j + 1].term)
    //@ decreases log.length - i
    if (log[i].term > log[i + 1].term) return false;
  }
  return true;
}

export function logsAgreeUpTo(a: LogEntry[], b: LogEntry[], len: number): boolean {
  //@ verify
  //@ contract Prefix agreement: two logs have identical terms and semantic payloads across the first len entries.
  //@ requires 0 <= len && len <= a.length && len <= b.length
  //@ ensures \result === forall(i, 0 <= i && i < len ==> logEntryEquals(a[i], b[i]))
  for (let i = 0; i < len; i++) {
    //@ invariant 0 <= i && i <= len
    //@ invariant forall(j, 0 <= j && j < i ==> logEntryEquals(a[j], b[j]))
    //@ decreases len - i
    if (!logEntryEquals(a[i], b[i])) return false;
  }
  return true;
}

// ── 2. Unbounded quorum & constructive quorum intersection ────

export function isQuorum(votes: number, clusterSize: number): boolean {
  //@ verify
  //@ contract Strict majority quorum predicate: true iff votes strictly exceeds half of clusterSize.
  //@ requires clusterSize >= 1
  //@ ensures \result === (votes * 2 > clusterSize)
  return votes * 2 > clusterSize;
}

export function countVotes(votes: boolean[]): number {
  //@ verify
  //@ contract Counts granted votes in a boolean ballot vector, bounded between 0 and votes.length.
  //@ decreases votes.length
  //@ ensures 0 <= \result && \result <= votes.length
  if (votes.length === 0) return 0;
  return (votes[0] ? 1 : 0) + countVotes(votes.slice(1));
}

export function countBothVotes(a: boolean[], b: boolean[]): number {
  //@ verify
  //@ contract Counts nodes present in both ballot vectors; obeys the inclusion-exclusion bound countVotes(a) + countVotes(b) <= a.length + countBothVotes(a, b).
  //@ requires a.length === b.length
  //@ decreases a.length
  //@ ensures 0 <= \result && \result <= a.length
  //@ ensures countVotes(a) + countVotes(b) <= a.length + \result
  if (a.length === 0) return 0;
  return (a[0] && b[0] ? 1 : 0) + countBothVotes(a.slice(1), b.slice(1));
}

export function findQuorumOverlapFrom(a: boolean[], b: boolean[], idx: number): number {
  //@ verify
  //@ contract Leftmost overlap witness search from idx: returns the first node index voting in both quorums, or -1 if none exists at or after idx.
  //@ requires a.length === b.length && 0 <= idx && idx <= a.length
  //@ decreases a.length - idx
  //@ ensures \result === -1 || (idx <= \result && \result < a.length)
  //@ ensures \result >= 0 ==> (a[\result] && b[\result])
  //@ ensures \result >= 0 ==> forall(i, idx <= i && i < \result ==> !(a[i] && b[i]))
  //@ ensures \result === -1 ==> forall(i, idx <= i && i < a.length ==> !(a[i] && b[i]))
  if (idx === a.length) return -1;
  if (a[idx] && b[idx]) return idx;
  return findQuorumOverlapFrom(a, b, idx + 1);
}

export function findQuorumOverlap(a: boolean[], b: boolean[]): number {
  //@ verify
  //@ contract Constructive Quorum Intersection (unbounded for all cluster sizes N >= 1): any two strict majorities share at least one common voter, returned as the leftmost overlapping index.
  //@ requires a.length >= 1 && a.length === b.length
  //@ requires isQuorum(countVotes(a), a.length) && isQuorum(countVotes(b), b.length)
  //@ ensures 0 <= \result && \result < a.length
  //@ ensures a[\result] && b[\result]
  //@ ensures forall(i, 0 <= i && i < \result ==> !(a[i] && b[i]))
  return findQuorumOverlapFrom(a, b, 0);
}

export function countReplicatedAt(matchIndices: number[], targetIndex: number): number {
  //@ verify
  //@ contract Counts how many nodes in matchIndices have replicated at least up to targetIndex (lowers to Quint foldl).
  //@ decreases matchIndices.length
  //@ ensures 0 <= \result && \result <= matchIndices.length
  if (matchIndices.length === 0) return 0;
  return (matchIndices[0] >= targetIndex ? 1 : 0) + countReplicatedAt(matchIndices.slice(1), targetIndex);
}

// ── 3. Election safety & log up-to-date restriction (§5.4.1) ──

export function isLogUpToDate(
  candLastTerm: number,
  candLastIdx: number,
  voterLastTerm: number,
  voterLastIdx: number,
): boolean {
  //@ verify
  //@ contract Raft §5.4.1 log up-to-date order: candidate's log is at least as up-to-date as voter's iff its last term is higher, or equal with at least as many entries.
  //@ ensures \result === (candLastTerm > voterLastTerm || (candLastTerm === voterLastTerm && candLastIdx >= voterLastIdx))
  return candLastTerm > voterLastTerm || (candLastTerm === voterLastTerm && candLastIdx >= voterLastIdx);
}

export function canGrantVote(
  currentTerm: number,
  votedFor: string,
  voterLog: LogEntry[],
  reqTerm: number,
  candidateId: string,
  candLastLogIdx: number,
  candLastLogTerm: number,
): boolean {
  //@ verify
  //@ contract RequestVote admission (§5.2, §5.4.1): grants a vote iff reqTerm >= currentTerm, the voter has not voted for another candidate in reqTerm, and the candidate's log is at least as up-to-date as the voter's.
  //@ requires currentTerm >= 0 && reqTerm >= 0 && candLastLogIdx >= 0 && candLastLogTerm >= 0
  //@ ensures \result === (reqTerm >= currentTerm && (reqTerm > currentTerm || votedFor === "" || votedFor === candidateId) && isLogUpToDate(candLastLogTerm, candLastLogIdx, lastLogTerm(voterLog), lastLogIndex(voterLog)))
  return (
    reqTerm >= currentTerm &&
    (reqTerm > currentTerm || votedFor === "" || votedFor === candidateId) &&
    isLogUpToDate(candLastLogTerm, candLastLogIdx, lastLogTerm(voterLog), lastLogIndex(voterLog))
  );
}

// ── 4. Log matching & safe AppendEntries reconciliation (§5.3) ─

export function prevLogMatches(log: LogEntry[], prevLogIndex: number, prevLogTerm: number): boolean {
  //@ verify
  //@ contract AppendEntries consistency check (§5.3): true iff prevLogIndex is 0 or the follower's log contains an entry at 1-based prevLogIndex with term prevLogTerm.
  //@ requires prevLogIndex >= 0
  //@ ensures \result === (prevLogIndex === 0 || (prevLogIndex <= log.length && log[prevLogIndex - 1].term === prevLogTerm))
  return prevLogIndex === 0 || (prevLogIndex <= log.length && log[prevLogIndex - 1].term === prevLogTerm);
}

export function canAcceptAppend(
  currentTerm: number,
  reqTerm: number,
  log: LogEntry[],
  prevLogIndex: number,
  prevLogTerm: number,
): boolean {
  //@ verify
  //@ contract AppendEntries admission (§5.3): accepts an AppendEntries RPC iff reqTerm >= currentTerm and the follower's log matches (prevLogIndex, prevLogTerm).
  //@ requires currentTerm >= 0 && reqTerm >= 0 && prevLogIndex >= 0
  //@ ensures \result === (reqTerm >= currentTerm && prevLogMatches(log, prevLogIndex, prevLogTerm))
  return reqTerm >= currentTerm && prevLogMatches(log, prevLogIndex, prevLogTerm);
}

//@ inline-ensures
export function findFirstConflictInRange(
  log: LogEntry[],
  prevLogIndex: number,
  entries: LogEntry[],
  lo: number,
  hi: number,
): number {
  //@ verify
  //@ contract Left-first divide-and-conquer scan in entries[lo..hi-1] for the first position where the follower log ends or has a conflicting term, or hi if all entries in [lo..hi-1] match (O(log n) stack depth).
  //@ requires 0 <= prevLogIndex && prevLogIndex <= log.length
  //@ requires 0 <= lo && lo <= hi && hi <= entries.length
  //@ decreases hi - lo
  //@ ensures lo <= \result && \result <= hi
  //@ ensures forall(j, lo <= j && j < \result ==> prevLogIndex + j < log.length && log[prevLogIndex + j].term === entries[j].term)
  //@ ensures \result < hi ==> (prevLogIndex + \result >= log.length || log[prevLogIndex + \result].term !== entries[\result].term)
  if (lo === hi) return hi;
  if (hi - lo === 1) {
    const pos = prevLogIndex + lo;
    if (pos >= log.length || log[pos].term !== entries[lo].term) return lo;
    return hi;
  }
  const mid = lo + Math.floor((hi - lo) / 2);
  const left = findFirstConflictInRange(log, prevLogIndex, entries, lo, mid);
  if (left < mid) return left;
  return findFirstConflictInRange(log, prevLogIndex, entries, mid, hi);
}

export function findFirstConflict(
  log: LogEntry[],
  prevLogIndex: number,
  entries: LogEntry[],
): number {
  //@ verify
  //@ contract First divergence offset in AppendEntries (§5.3): smallest k in [0, entries.length] where log[prevLogIndex + k] is missing or has a different term, or entries.length if all incoming entries already match.
  //@ requires 0 <= prevLogIndex && prevLogIndex <= log.length
  //@ ensures 0 <= \result && \result <= entries.length
  //@ ensures forall(j, 0 <= j && j < \result ==> prevLogIndex + j < log.length && log[prevLogIndex + j].term === entries[j].term)
  //@ ensures \result < entries.length ==> (prevLogIndex + \result >= log.length || log[prevLogIndex + \result].term !== entries[\result].term)
  return findFirstConflictInRange(log, prevLogIndex, entries, 0, entries.length);
}

export function takePrefix(log: LogEntry[], count: number): LogEntry[] {
  //@ verify
  //@ contract Exact log prefix: returns the first count entries of log unchanged.
  //@ requires 0 <= count && count <= log.length
  //@ ensures \result.length === count
  //@ ensures forall(i, 0 <= i && i < count ==> \result[i] === log[i])
  return log.slice(0, count);
}

export function sliceFrom(entries: LogEntry[], offset: number): LogEntry[] {
  //@ verify
  //@ contract Exact log suffix from offset: returns entries[offset..entries.length-1] unchanged.
  //@ requires 0 <= offset && offset <= entries.length
  //@ ensures \result.length === entries.length - offset
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i] === entries[offset + i])
  return entries.slice(offset);
}

export function concatLogs(prefix: LogEntry[], suffix: LogEntry[]): LogEntry[] {
  //@ verify
  //@ contract Concatenates two logs while preserving every element in exact order.
  //@ ensures \result.length === prefix.length + suffix.length
  //@ ensures forall(i, 0 <= i && i < prefix.length ==> \result[i] === prefix[i])
  //@ ensures forall(j, 0 <= j && j < suffix.length ==> \result[prefix.length + j] === suffix[j])
  return prefix.concat(suffix);
}

export function mergeLog(
  log: LogEntry[],
  prevLogIndex: number,
  entries: LogEntry[],
): LogEntry[] {
  //@ verify
  //@ contract Safe AppendEntries log reconciliation (§5.3): if all incoming entries already match the follower log, returns the full follower log untouched (never truncating a longer suffix on reordered RPCs); otherwise preserves log[0..prevLogIndex+conflict-1] and installs entries[conflict..].
  //@ requires 0 <= prevLogIndex && prevLogIndex <= log.length
  //@ ensures findFirstConflict(log, prevLogIndex, entries) === entries.length ==> \result.length === log.length && forall(i, 0 <= i && i < log.length ==> \result[i] === log[i])
  //@ ensures findFirstConflict(log, prevLogIndex, entries) < entries.length ==> \result.length === prevLogIndex + entries.length
  //@ ensures forall(i, 0 <= i && i < prevLogIndex + findFirstConflict(log, prevLogIndex, entries) ==> \result[i] === log[i])
  //@ ensures findFirstConflict(log, prevLogIndex, entries) < entries.length ==> forall(j, findFirstConflict(log, prevLogIndex, entries) <= j && j < entries.length ==> \result[prevLogIndex + j] === entries[j])
  const conflict = findFirstConflict(log, prevLogIndex, entries);
  if (conflict === entries.length) {
    return log;
  }
  const kept = takePrefix(log, prevLogIndex + conflict);
  const tail = sliceFrom(entries, conflict);
  return concatLogs(kept, tail);
}

// ── 5. Raft Figure 8 commit rule & leader commitIndex (§5.4.2) ─

export function canCommitIndex(
  log: LogEntry[],
  matchIndices: number[],
  clusterSize: number,
  currentTerm: number,
  currentCommit: number,
  idx: number,
): boolean {
  //@ verify
  //@ contract Raft §5.4.2 / Figure 8 commit guard: a leader may advance commitIndex to 1-based idx iff idx > currentCommit, the entry at idx was created in currentTerm (the Figure 8 rule), and a strict majority of the cluster has replicated idx.
  //@ requires clusterSize >= 1 && currentCommit >= 0 && 1 <= idx && idx <= log.length
  //@ ensures \result === (idx > currentCommit && log[idx - 1].term === currentTerm && isQuorum(countReplicatedAt(matchIndices, idx), clusterSize))
  return (
    idx > currentCommit &&
    log[idx - 1].term === currentTerm &&
    isQuorum(countReplicatedAt(matchIndices, idx), clusterSize)
  );
}

//@ inline-ensures
export function computeCommitIndexInRange(
  log: LogEntry[],
  matchIndices: number[],
  clusterSize: number,
  currentTerm: number,
  currentCommit: number,
  lo: number,
  hi: number,
): number {
  //@ verify
  //@ contract Right-first divide-and-conquer search over (lo..hi] for the highest commit-eligible index, returning lo if none qualifies (O(log n) stack depth).
  //@ requires clusterSize >= 1 && 0 <= currentCommit && currentCommit <= log.length
  //@ requires currentCommit <= lo && lo <= hi && hi <= log.length
  //@ decreases hi - lo
  //@ ensures lo <= \result && \result <= hi
  //@ ensures \result > lo ==> canCommitIndex(log, matchIndices, clusterSize, currentTerm, currentCommit, \result)
  //@ ensures forall(k, \result < k && k <= hi ==> !canCommitIndex(log, matchIndices, clusterSize, currentTerm, currentCommit, k))
  if (lo === hi) return lo;
  if (hi - lo === 1) {
    return canCommitIndex(log, matchIndices, clusterSize, currentTerm, currentCommit, hi) ? hi : lo;
  }
  const mid = lo + Math.floor((hi - lo) / 2);
  const right = computeCommitIndexInRange(
    log,
    matchIndices,
    clusterSize,
    currentTerm,
    currentCommit,
    mid,
    hi,
  );
  if (right > mid) return right;
  return computeCommitIndexInRange(
    log,
    matchIndices,
    clusterSize,
    currentTerm,
    currentCommit,
    lo,
    mid,
  );
}

export function computeCommitIndex(
  log: LogEntry[],
  matchIndices: number[],
  clusterSize: number,
  currentTerm: number,
  currentCommit: number,
): number {
  //@ verify
  //@ contract Leader commit advancement (§5.4.2): returns the highest log index > currentCommit satisfying canCommitIndex (current-term + majority quorum), or currentCommit if none qualifies.
  //@ requires clusterSize >= 1 && 0 <= currentCommit && currentCommit <= log.length
  //@ ensures currentCommit <= \result && \result <= log.length
  //@ ensures \result > currentCommit ==> canCommitIndex(log, matchIndices, clusterSize, currentTerm, currentCommit, \result)
  //@ ensures forall(k, \result < k && k <= log.length ==> !canCommitIndex(log, matchIndices, clusterSize, currentTerm, currentCommit, k))
  return computeCommitIndexInRange(
    log,
    matchIndices,
    clusterSize,
    currentTerm,
    currentCommit,
    currentCommit,
    log.length,
  );
}

export function advanceFollowerCommit(
  currentCommit: number,
  leaderCommit: number,
  logLen: number,
): number {
  //@ verify
  //@ contract Follower commit advancement (§5.3): monotonically advances commitIndex to min(leaderCommit, logLen) when leaderCommit > currentCommit.
  //@ requires 0 <= currentCommit && currentCommit <= logLen && leaderCommit >= 0
  //@ ensures \result === (leaderCommit > currentCommit ? (leaderCommit < logLen ? leaderCommit : logLen) : currentCommit)
  if (leaderCommit > currentCommit) {
    return leaderCommit < logLen ? leaderCommit : logLen;
  }
  return currentCommit;
}

// ── 6. Log compaction & snapshots (§7, offset-translated indices) ──

export function snapLastLogIndex(snapshotIndex: number, log: LogEntry[]): number {
  //@ verify
  //@ contract Logical 1-based last log index when entries 1..snapshotIndex are compacted into a snapshot.
  //@ requires snapshotIndex >= 0
  //@ ensures \result === snapshotIndex + log.length
  return snapshotIndex + log.length;
}

export function snapLastLogTerm(snapshotIndex: number, snapshotTerm: number, log: LogEntry[]): number {
  //@ verify
  //@ contract Logical last log term: returns snapshotTerm when suffix is empty, otherwise the last suffix entry's term.
  //@ requires snapshotIndex >= 0 && snapshotTerm >= 0
  //@ ensures \result === (log.length === 0 ? snapshotTerm : log[log.length - 1].term)
  return log.length === 0 ? snapshotTerm : log[log.length - 1].term;
}

export function snapTermAt(
  snapshotIndex: number,
  snapshotTerm: number,
  log: LogEntry[],
  index: number,
): number {
  //@ verify
  //@ contract Offset-translated term lookup (§7): returns snapshotTerm at snapshotIndex, the suffix entry term for snapshotIndex < index <= snapshotIndex + log.length, and -1 if compacted or past end.
  //@ requires snapshotIndex >= 0 && snapshotTerm >= 0
  //@ ensures \result === (index < snapshotIndex ? -1 : (index === snapshotIndex ? snapshotTerm : (index <= snapshotIndex + log.length ? log[index - snapshotIndex - 1].term : -1)))
  if (index < snapshotIndex) return -1;
  if (index === snapshotIndex) return snapshotTerm;
  if (index <= snapshotIndex + log.length) return log[index - snapshotIndex - 1].term;
  return -1;
}

export function snapPrevLogMatches(
  snapshotIndex: number,
  snapshotTerm: number,
  log: LogEntry[],
  prevLogIndex: number,
  prevLogTerm: number,
): boolean {
  //@ verify
  //@ contract Snapshot-aware AppendEntries consistency check (§7): matches iff prevLogIndex is 0, matches the snapshot boundary (snapshotIndex, snapshotTerm), or matches an in-bounds suffix entry.
  //@ requires snapshotIndex >= 0 && snapshotTerm >= 0 && prevLogIndex >= 0
  //@ ensures \result === (prevLogIndex === 0 || (prevLogIndex === snapshotIndex && snapshotTerm === prevLogTerm) || (prevLogIndex > snapshotIndex && prevLogIndex <= snapshotIndex + log.length && log[prevLogIndex - snapshotIndex - 1].term === prevLogTerm))
  if (prevLogIndex === 0) return true;
  if (prevLogIndex === snapshotIndex) return snapshotTerm === prevLogTerm;
  return (
    prevLogIndex > snapshotIndex &&
    prevLogIndex <= snapshotIndex + log.length &&
    log[prevLogIndex - snapshotIndex - 1].term === prevLogTerm
  );
}

export function canCompactLog(
  snapshotIndex: number,
  commitIndex: number,
  lastApplied: number,
  snapshotAppliedIndex: number,
  snapshotConfig: ClusterConfig,
  log: LogEntry[],
  compactTo: number,
): boolean {
  //@ verify
  //@ contract Log compaction safety guard (§7): a node may advance its snapshot to compactTo only when compactTo strictly exceeds snapshotIndex, never exceeds commitIndex or lastApplied, matches snapshotAppliedIndex exactly, and yields a valid non-empty unique voting configuration at compactTo.
  //@ requires snapshotIndex >= 0 && commitIndex >= snapshotIndex && commitIndex <= snapshotIndex + log.length
  //@ requires 0 <= lastApplied && lastApplied <= commitIndex && snapshotAppliedIndex >= 0
  //@ ensures \result === (compactTo > snapshotIndex && compactTo <= commitIndex && compactTo <= lastApplied && compactTo === snapshotAppliedIndex && hasValidConfigAfterPrefix(snapshotConfig, log, compactTo - snapshotIndex))
  if (
    compactTo <= snapshotIndex ||
    compactTo > commitIndex ||
    compactTo > lastApplied ||
    compactTo !== snapshotAppliedIndex
  ) {
    return false;
  }
  return hasValidConfigAfterPrefix(snapshotConfig, log, compactTo - snapshotIndex);
}

export function compactLogSuffix(
  snapshotIndex: number,
  log: LogEntry[],
  compactTo: number,
): LogEntry[] {
  //@ verify
  //@ contract Suffix retention after local compaction (§7): drops entries up to compactTo and preserves every remaining entry log[(compactTo - snapshotIndex) + i] verbatim.
  //@ requires snapshotIndex >= 0 && snapshotIndex <= compactTo && compactTo <= snapshotIndex + log.length
  //@ ensures \result.length === snapshotIndex + log.length - compactTo
  //@ ensures forall(i, 0 <= i && i < \result.length ==> \result[i] === log[(compactTo - snapshotIndex) + i])
  return sliceFrom(log, compactTo - snapshotIndex);
}

export function canAcceptSnapshot(
  currentTerm: number,
  reqTerm: number,
  snapshotIndex: number,
  commitIndex: number,
  lastIncludedIndex: number,
  reqConfig: ClusterConfig,
): boolean {
  //@ verify
  //@ contract InstallSnapshot admission (§7): accepts a snapshot only from a current or newer term, only when lastIncludedIndex strictly advances past both snapshotIndex and commitIndex, and only when reqConfig is a valid non-empty unique voting configuration.
  //@ requires currentTerm >= 0 && reqTerm >= 0 && snapshotIndex >= 0 && commitIndex >= snapshotIndex && lastIncludedIndex >= 0
  //@ ensures \result === (reqTerm >= currentTerm && lastIncludedIndex > snapshotIndex && lastIncludedIndex > commitIndex && isValidVotingConfig(reqConfig))
  return (
    reqTerm >= currentTerm &&
    lastIncludedIndex > snapshotIndex &&
    lastIncludedIndex > commitIndex &&
    isValidVotingConfig(reqConfig)
  );
}

export function installSnapshotSuffix(
  snapshotIndex: number,
  log: LogEntry[],
  lastIncludedIndex: number,
  lastIncludedTerm: number,
): LogEntry[] {
  //@ verify
  //@ contract InstallSnapshot log retention rule (§7 Step 6): if the existing log suffix has an entry at lastIncludedIndex with matching term lastIncludedTerm, retains all following entries; otherwise discards the suffix.
  //@ requires snapshotIndex >= 0 && lastIncludedIndex > snapshotIndex
  //@ ensures (lastIncludedIndex <= snapshotIndex + log.length && log[lastIncludedIndex - snapshotIndex - 1].term === lastIncludedTerm) ==> (\result.length === snapshotIndex + log.length - lastIncludedIndex && forall(i, 0 <= i && i < \result.length ==> \result[i] === log[(lastIncludedIndex - snapshotIndex) + i]))
  //@ ensures !(lastIncludedIndex <= snapshotIndex + log.length && log[lastIncludedIndex - snapshotIndex - 1].term === lastIncludedTerm) ==> \result.length === 0
  if (
    lastIncludedIndex <= snapshotIndex + log.length &&
    log[lastIncludedIndex - snapshotIndex - 1].term === lastIncludedTerm
  ) {
    return sliceFrom(log, lastIncludedIndex - snapshotIndex);
  }
  return [];
}

export function nextIndexOnReject(
  currentNext: number,
  conflictTerm: number,
  conflictIndex: number,
): number {
  //@ verify
  //@ contract Safe nextIndex backtracking on rejected AppendEntries: always stays >= 1 and jumps to conflictIndex when a valid earlier conflict hint is provided, otherwise decrements by 1.
  //@ requires currentNext >= 1 && conflictIndex >= 1
  //@ ensures \result === (conflictTerm > 0 && conflictIndex < currentNext ? conflictIndex : (currentNext > 1 ? currentNext - 1 : 1))
  if (conflictTerm > 0 && conflictIndex < currentNext) {
    return conflictIndex;
  }
  return currentNext > 1 ? currentNext - 1 : 1;
}

// ── 7. Joint-consensus dynamic membership changes (§6) ────────

export function isJointQuorum(
  oldVotes: number,
  oldSize: number,
  newVotes: number,
  newSize: number,
  inJoint: boolean,
): boolean {
  //@ verify
  //@ contract Raft §6 Joint-Consensus quorum predicate: requires a strict majority of C_old, and whenever inJoint is true ALSO requires a strict majority of C_new.
  //@ requires oldSize >= 1 && (!inJoint || newSize >= 1)
  //@ ensures \result === (isQuorum(oldVotes, oldSize) && (!inJoint || isQuorum(newVotes, newSize)))
  return isQuorum(oldVotes, oldSize) && (!inJoint || isQuorum(newVotes, newSize));
}

export function canStartConfigChange(
  isLeader: boolean,
  inJoint: boolean,
  commitIndex: number,
  lastConfigIndex: number,
): boolean {
  //@ verify
  //@ contract Raft §6 one-change-at-a-time guard: only a leader not currently in a joint configuration whose previous configuration entry is already committed may initiate a new configuration change.
  //@ requires commitIndex >= 0 && lastConfigIndex >= 0
  //@ ensures \result === (isLeader && !inJoint && commitIndex >= lastConfigIndex)
  return isLeader && !inJoint && commitIndex >= lastConfigIndex;
}

export function canCommitJointIndex(
  log: LogEntry[],
  oldMatchIndices: number[],
  oldSize: number,
  newMatchIndices: number[],
  newSize: number,
  inJoint: boolean,
  currentTerm: number,
  currentCommit: number,
  idx: number,
): boolean {
  //@ verify
  //@ contract Joint-consensus Figure 8 commit guard (§5.4.2 + §6): advances commitIndex to idx iff idx > currentCommit, log[idx - 1].term === currentTerm, and both C_old (and C_new when inJoint) have replicated idx to a strict majority.
  //@ requires oldSize >= 1 && (!inJoint || newSize >= 1) && currentCommit >= 0 && 1 <= idx && idx <= log.length
  //@ ensures \result === (idx > currentCommit && log[idx - 1].term === currentTerm && isJointQuorum(countReplicatedAt(oldMatchIndices, idx), oldSize, countReplicatedAt(newMatchIndices, idx), newSize, inJoint))
  return (
    idx > currentCommit &&
    log[idx - 1].term === currentTerm &&
    isJointQuorum(
      countReplicatedAt(oldMatchIndices, idx),
      oldSize,
      countReplicatedAt(newMatchIndices, idx),
      newSize,
      inJoint,
    )
  );
}

//@ inline-ensures
export function computeJointCommitIndexInRange(
  log: LogEntry[],
  oldMatchIndices: number[],
  oldSize: number,
  newMatchIndices: number[],
  newSize: number,
  inJoint: boolean,
  currentTerm: number,
  currentCommit: number,
  lo: number,
  hi: number,
): number {
  //@ verify
  //@ contract Right-first divide-and-conquer search over (lo..hi] for the highest joint-consensus commit-eligible index, returning lo if none qualifies (O(log n) stack depth).
  //@ requires oldSize >= 1 && (!inJoint || newSize >= 1) && 0 <= currentCommit && currentCommit <= log.length
  //@ requires currentCommit <= lo && lo <= hi && hi <= log.length
  //@ decreases hi - lo
  //@ ensures lo <= \result && \result <= hi
  //@ ensures \result > lo ==> canCommitJointIndex(log, oldMatchIndices, oldSize, newMatchIndices, newSize, inJoint, currentTerm, currentCommit, \result)
  //@ ensures forall(k, \result < k && k <= hi ==> !canCommitJointIndex(log, oldMatchIndices, oldSize, newMatchIndices, newSize, inJoint, currentTerm, currentCommit, k))
  if (lo === hi) return lo;
  if (hi - lo === 1) {
    return canCommitJointIndex(
      log,
      oldMatchIndices,
      oldSize,
      newMatchIndices,
      newSize,
      inJoint,
      currentTerm,
      currentCommit,
      hi,
    )
      ? hi
      : lo;
  }
  const mid = lo + Math.floor((hi - lo) / 2);
  const right = computeJointCommitIndexInRange(
    log,
    oldMatchIndices,
    oldSize,
    newMatchIndices,
    newSize,
    inJoint,
    currentTerm,
    currentCommit,
    mid,
    hi,
  );
  if (right > mid) return right;
  return computeJointCommitIndexInRange(
    log,
    oldMatchIndices,
    oldSize,
    newMatchIndices,
    newSize,
    inJoint,
    currentTerm,
    currentCommit,
    lo,
    mid,
  );
}

export function computeJointCommitIndex(
  log: LogEntry[],
  oldMatchIndices: number[],
  oldSize: number,
  newMatchIndices: number[],
  newSize: number,
  inJoint: boolean,
  currentTerm: number,
  currentCommit: number,
): number {
  //@ verify
  //@ contract Joint-consensus leader commit advancement (§5.4.2 + §6): returns the highest index > currentCommit satisfying canCommitJointIndex, or currentCommit if none qualifies.
  //@ requires oldSize >= 1 && (!inJoint || newSize >= 1) && 0 <= currentCommit && currentCommit <= log.length
  //@ ensures currentCommit <= \result && \result <= log.length
  //@ ensures \result > currentCommit ==> canCommitJointIndex(log, oldMatchIndices, oldSize, newMatchIndices, newSize, inJoint, currentTerm, currentCommit, \result)
  //@ ensures forall(k, \result < k && k <= log.length ==> !canCommitJointIndex(log, oldMatchIndices, oldSize, newMatchIndices, newSize, inJoint, currentTerm, currentCommit, k))
  return computeJointCommitIndexInRange(
    log,
    oldMatchIndices,
    oldSize,
    newMatchIndices,
    newSize,
    inJoint,
    currentTerm,
    currentCommit,
    currentCommit,
    log.length,
  );
}

// ── 8. Three-stage DurabilityGate & effect authorization ──────

export function canStartTransition(phase: GatePhase): boolean {
  //@ verify
  //@ contract Stage 1 admission: a new protocol transition may start only while GatePhase is ready (never while awaiting_persist or halted).
  //@ ensures \result === (phase === "ready")
  return phase === "ready";
}

export function canConfirmPersist(phase: GatePhase): boolean {
  //@ verify
  //@ contract Stage 2B persistence confirmation: confirmPersist() is permitted only while awaiting_persist.
  //@ ensures \result === (phase === "awaiting_persist")
  return phase === "awaiting_persist";
}

export function canFailPersist(phase: GatePhase): boolean {
  //@ verify
  //@ contract Stage 2B persistence failure latch: failPersist() transitions awaiting_persist into halted.
  //@ ensures \result === (phase === "awaiting_persist")
  return phase === "awaiting_persist";
}

export function nextGatePhaseOnPropose(
  phase: GatePhase,
  preDurable: DurableState,
  nextDurable: DurableState,
): GatePhase {
  //@ verify
  //@ contract Stage 1 -> Stage 2 branch: unchanged durable state stays ready (Path 2A immediate release); any durable mutation enters awaiting_persist (Path 2B persisted release); non-ready phases remain unchanged.
  //@ ensures \result === (phase !== "ready" ? phase : (durableEquals(preDurable, nextDurable) ? "ready" : "awaiting_persist"))
  if (phase !== "ready") return phase;
  return durableEquals(preDurable, nextDurable) ? "ready" : "awaiting_persist";
}

export function deriveApplyStatus(snapshotIndex: number, lastApplied: number): ApplyStatus {
  //@ verify
  //@ contract Derives Stage 3 applyStatus: restore_pending whenever lastApplied lags snapshotIndex, synced otherwise.
  //@ requires snapshotIndex >= 0 && lastApplied >= 0
  //@ ensures \result === (lastApplied < snapshotIndex ? "restore_pending" : "synced")
  return lastApplied < snapshotIndex ? "restore_pending" : "synced";
}

export function canExposeLocalRead(phase: GatePhase, applyStatus: ApplyStatus): boolean {
  //@ verify
  //@ contract Direct local state-machine reads are permitted only when the node is not halted and its application state is synced (never exposing dirty/unrestored state after failApply or before snapshot restore).
  //@ ensures \result === (phase !== "halted" && applyStatus === "synced")
  return phase !== "halted" && applyStatus === "synced";
}

export function canSendVoteResponse(
  phase: GatePhase,
  durable: DurableState,
  respTerm: number,
  respTo: string,
  granted: boolean,
): boolean {
  //@ verify
  //@ contract Post-persistence RequestVoteResp authorization: gate must be ready, response term must equal confirmed durable.currentTerm, and a granted vote requires durable.votedFor === respTo.
  //@ requires durable.currentTerm >= 0 && respTerm >= 0
  //@ ensures \result === (phase === "ready" && respTerm === durable.currentTerm && (!granted || durable.votedFor === respTo))
  return phase === "ready" && respTerm === durable.currentTerm && (!granted || durable.votedFor === respTo);
}

//@ inline-ensures
export function appendEntriesMatchInRange(
  durableLog: LogEntry[],
  snapshotIndex: number,
  reqPrevLogIdx: number,
  reqEntries: LogEntry[],
  lo: number,
  hi: number,
): boolean {
  //@ verify
  //@ contract Divide-and-conquer verification that reqEntries[lo..hi-1] match durableLog verbatim at their logical Raft indices (O(log n) stack depth).
  //@ requires snapshotIndex >= 0 && reqPrevLogIdx >= 0
  //@ requires 0 <= lo && lo <= hi && hi <= reqEntries.length
  //@ requires lo < hi ==> reqPrevLogIdx + lo >= snapshotIndex
  //@ requires lo < hi ==> reqPrevLogIdx + hi <= snapshotIndex + durableLog.length
  //@ decreases hi - lo
  //@ ensures \result === forall(j, lo <= j && j < hi ==> logEntryEquals(reqEntries[j], durableLog[(reqPrevLogIdx + j) - snapshotIndex]))
  if (lo === hi) return true;
  if (hi - lo === 1) {
    return logEntryEquals(reqEntries[lo], durableLog[(reqPrevLogIdx + lo) - snapshotIndex]);
  }
  const mid = lo + Math.floor((hi - lo) / 2);
  if (!appendEntriesMatchInRange(durableLog, snapshotIndex, reqPrevLogIdx, reqEntries, lo, mid)) {
    return false;
  }
  return appendEntriesMatchInRange(durableLog, snapshotIndex, reqPrevLogIdx, reqEntries, mid, hi);
}

export function appendEntriesSuffixMatchesDurable(
  durable: DurableState,
  reqPrevLogIdx: number,
  reqEntries: LogEntry[],
): boolean {
  //@ verify
  //@ contract Verifies that every entry in reqEntries past durable.snapshotIndex is durably stored in durable.log verbatim (term + EntryPayload).
  //@ requires durable.snapshotIndex >= 0 && reqPrevLogIdx >= 0
  //@ requires reqPrevLogIdx + reqEntries.length <= durable.snapshotIndex + durable.log.length
  //@ ensures \result === forall(j, (reqPrevLogIdx < durable.snapshotIndex ? durable.snapshotIndex - reqPrevLogIdx : 0) <= j && j < reqEntries.length ==> logEntryEquals(reqEntries[j], durable.log[(reqPrevLogIdx + j) - durable.snapshotIndex]))
  const startOff = reqPrevLogIdx < durable.snapshotIndex ? durable.snapshotIndex - reqPrevLogIdx : 0;
  if (startOff >= reqEntries.length) return true;
  return appendEntriesMatchInRange(durable.log, durable.snapshotIndex, reqPrevLogIdx, reqEntries, startOff, reqEntries.length);
}

export function canSendAppendResponse(
  phase: GatePhase,
  durable: DurableState,
  reqPrevLogIdx: number,
  reqPrevLogTerm: number,
  reqEntries: LogEntry[],
  respTerm: number,
  success: boolean,
  matchIdx: number,
): boolean {
  //@ verify
  //@ contract Post-persistence AppendEntriesResp authorization: requires ready gate and term === durable.currentTerm; when success is true, either the RPC is fully covered by durable.snapshotIndex with matchIdx === durable.snapshotIndex, or matchIdx === reqPrevLogIdx + reqEntries.length <= durable last index, the boundary term matches durable, and every post-snapshot entry of reqEntries matches durable.log verbatim.
  //@ requires durable.currentTerm >= 0 && durable.snapshotIndex >= 0 && durable.snapshotTerm >= 0
  //@ requires reqPrevLogIdx >= 0 && reqPrevLogTerm >= 0 && respTerm >= 0 && matchIdx >= 0
  //@ ensures \result === (phase === "ready" && respTerm === durable.currentTerm && (!success || (reqPrevLogIdx + reqEntries.length <= durable.snapshotIndex ? matchIdx === durable.snapshotIndex : (matchIdx === reqPrevLogIdx + reqEntries.length && matchIdx <= snapLastLogIndex(durable.snapshotIndex, durable.log) && (reqPrevLogIdx >= durable.snapshotIndex ? snapPrevLogMatches(durable.snapshotIndex, durable.snapshotTerm, durable.log, reqPrevLogIdx, reqPrevLogTerm) : reqEntries[(durable.snapshotIndex - reqPrevLogIdx) - 1].term === durable.snapshotTerm) && appendEntriesSuffixMatchesDurable(durable, reqPrevLogIdx, reqEntries)))))
  if (phase !== "ready" || respTerm !== durable.currentTerm) return false;
  if (!success) return true;
  const endIdx = reqPrevLogIdx + reqEntries.length;
  if (endIdx <= durable.snapshotIndex) {
    return matchIdx === durable.snapshotIndex;
  }
  if (matchIdx !== endIdx || matchIdx > snapLastLogIndex(durable.snapshotIndex, durable.log)) {
    return false;
  }
  const boundaryOk =
    reqPrevLogIdx >= durable.snapshotIndex
      ? snapPrevLogMatches(durable.snapshotIndex, durable.snapshotTerm, durable.log, reqPrevLogIdx, reqPrevLogTerm)
      : reqEntries[(durable.snapshotIndex - reqPrevLogIdx) - 1].term === durable.snapshotTerm;
  if (!boundaryOk) return false;
  return appendEntriesSuffixMatchesDurable(durable, reqPrevLogIdx, reqEntries);
}

export function canSendInstallSnapshotResponse(
  phase: GatePhase,
  durable: DurableState,
  commitIndex: number,
  reqLastIncludedIndex: number,
  reqConfig: ClusterConfig,
  respTerm: number,
  success: boolean,
  matchIdx: number,
): boolean {
  //@ verify
  //@ contract Post-persistence InstallSnapshotResp authorization: requires ready gate and term === durable.currentTerm; when success is true, reqConfig must be a valid voting config and either durable.snapshotIndex >= reqLastIncludedIndex with matchIdx === durable.snapshotIndex and valid durable.snapshotConfig (installed), or reqLastIncludedIndex <= commitIndex with matchIdx === max(durable.snapshotIndex, commitIndex) <= durable last index (already durably covered).
  //@ requires durable.currentTerm >= 0 && durable.snapshotIndex >= 0 && commitIndex >= durable.snapshotIndex
  //@ requires reqLastIncludedIndex >= 0 && respTerm >= 0 && matchIdx >= 0
  //@ ensures \result === (phase === "ready" && respTerm === durable.currentTerm && (!success || (isValidVotingConfig(reqConfig) && ((durable.snapshotIndex >= reqLastIncludedIndex && matchIdx === durable.snapshotIndex && isValidVotingConfig(durable.snapshotConfig)) || (reqLastIncludedIndex <= commitIndex && matchIdx === (durable.snapshotIndex >= commitIndex ? durable.snapshotIndex : commitIndex) && matchIdx <= snapLastLogIndex(durable.snapshotIndex, durable.log))))))
  if (phase !== "ready" || respTerm !== durable.currentTerm) return false;
  if (!success) return true;
  if (!isValidVotingConfig(reqConfig)) return false;
  const installedBranch =
    durable.snapshotIndex >= reqLastIncludedIndex &&
    matchIdx === durable.snapshotIndex &&
    isValidVotingConfig(durable.snapshotConfig);
  const maxBound = durable.snapshotIndex >= commitIndex ? durable.snapshotIndex : commitIndex;
  const coveredBranch =
    reqLastIncludedIndex <= commitIndex &&
    matchIdx === maxBound &&
    matchIdx <= snapLastLogIndex(durable.snapshotIndex, durable.log);
  return installedBranch || coveredBranch;
}

export function canRestoreSnapshot(
  phase: GatePhase,
  applyStatus: ApplyStatus,
  durableSnapshotIndex: number,
  lastApplied: number,
  restoreIndex: number,
): boolean {
  //@ verify
  //@ contract Stage 3 snapshot restoration guard: confirmSnapshotRestored(restoreIndex) is permitted iff gate is ready, applyStatus is restore_pending, restoreIndex === durableSnapshotIndex, and durableSnapshotIndex > lastApplied.
  //@ requires durableSnapshotIndex >= 0 && lastApplied >= 0 && restoreIndex >= 0
  //@ ensures \result === (phase === "ready" && applyStatus === "restore_pending" && restoreIndex === durableSnapshotIndex && durableSnapshotIndex > lastApplied)
  return (
    phase === "ready" &&
    applyStatus === "restore_pending" &&
    restoreIndex === durableSnapshotIndex &&
    durableSnapshotIndex > lastApplied
  );
}

export function canApplyNextEntry(
  phase: GatePhase,
  applyStatus: ApplyStatus,
  durableSnapshotIndex: number,
  commitIndex: number,
  lastApplied: number,
  nextIndex: number,
): boolean {
  //@ verify
  //@ contract Stage 3 sequential entry application guard: nextIndex must be lastApplied + 1 <= commitIndex while gate is ready, applyStatus is synced, and durableSnapshotIndex <= lastApplied.
  //@ requires durableSnapshotIndex >= 0 && commitIndex >= durableSnapshotIndex && lastApplied >= 0 && nextIndex >= 0
  //@ ensures \result === (phase === "ready" && applyStatus === "synced" && durableSnapshotIndex <= lastApplied && nextIndex === lastApplied + 1 && nextIndex <= commitIndex)
  return (
    phase === "ready" &&
    applyStatus === "synced" &&
    durableSnapshotIndex <= lastApplied &&
    nextIndex === lastApplied + 1 &&
    nextIndex <= commitIndex
  );
}

export function canCompleteClientProposal(
  phase: GatePhase,
  applyStatus: ApplyStatus,
  durableSnapshotIndex: number,
  commitIndex: number,
  lastApplied: number,
  proposalIndex: number,
  proposalTerm: number,
  proposalCommand: string,
  entry: LogEntry,
): boolean {
  //@ verify
  //@ contract Stage 3 client proposal completion guard: a pending proposal (proposalIndex, proposalTerm, proposalCommand) may resolve ok only during sequential application of a matching Command entry at proposalIndex.
  //@ requires durableSnapshotIndex >= 0 && commitIndex >= durableSnapshotIndex && lastApplied >= 0 && proposalIndex >= 0 && proposalTerm >= 0
  //@ ensures \result === (canApplyNextEntry(phase, applyStatus, durableSnapshotIndex, commitIndex, lastApplied, proposalIndex) && entry.term === proposalTerm && entry.payload.tag === "command" && entry.payload.command === proposalCommand)
  return (
    canApplyNextEntry(phase, applyStatus, durableSnapshotIndex, commitIndex, lastApplied, proposalIndex) &&
    entry.term === proposalTerm &&
    entry.payload.tag === "command" &&
    entry.payload.command === proposalCommand
  );
}

export function canCompactUnderGate(
  phase: GatePhase,
  applyStatus: ApplyStatus,
  durable: DurableState,
  commitIndex: number,
  lastApplied: number,
  snapshotAppliedIndex: number,
  compactTo: number,
): boolean {
  //@ verify
  //@ contract Gate-guarded compaction admission: requires ready gate, synced applyStatus, and canCompactLog over confirmed durable state.
  //@ requires durable.snapshotIndex >= 0 && commitIndex >= durable.snapshotIndex && commitIndex <= durable.snapshotIndex + durable.log.length
  //@ requires 0 <= lastApplied && lastApplied <= commitIndex && snapshotAppliedIndex >= 0
  //@ ensures \result === (phase === "ready" && applyStatus === "synced" && canCompactLog(durable.snapshotIndex, commitIndex, lastApplied, snapshotAppliedIndex, durable.snapshotConfig, durable.log, compactTo))
  return (
    phase === "ready" &&
    applyStatus === "synced" &&
    canCompactLog(
      durable.snapshotIndex,
      commitIndex,
      lastApplied,
      snapshotAppliedIndex,
      durable.snapshotConfig,
      durable.log,
      compactTo,
    )
  );
}
