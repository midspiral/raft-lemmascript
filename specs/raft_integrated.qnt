// Integrated Raft Protocol Specification (`DESIGN_VERIFICATION.md` §5.2)
//
// Combines in one lockstep model (directly replayed against 4 real `RaftNode`
// instances + fault-injectable storage + `HistoryStateMachine` in
// `test/mbt-integrated.ts` with ZERO synthetic RPC reconstruction):
//   - Semantic log entries (`EntryPayload`: Command / Config / Noop)
//   - Three-stage `DurabilityGate` (`ready` / `awaiting_persist` / `halted`)
//   - Distinct `disk` vs confirmed `durable` state, including both pre-rename
//     and post-rename (`diskWroteNew = true`) persistence failures and crashes
//     between `save()` and `confirmPersist()`
//   - Path 2A immediate commit-advancing heartbeats (no persistence) vs Path 2B
//   - Stage 3 `restore_pending` -> `synced` snapshot restoration, step-by-step
//     `applyNext` into index-preserving `appliedHistory`, `failApply()`, and
//     client proposal completion tied directly to `applyNext`
//   - §7 compaction at `lastApplied` + `InstallSnapshot` (including on an
//     unconfigured joiner `s4` before its first config entry)
//   - §6 Joint-Consensus reconfiguration C_old -> (C_old, C_new) -> C_new
//   - §8 election NoOp recovering prior-term entries across restarts
//
// Global invariants checked on every step:
//   1. CoreRaftSafetyInv
//   2. EffectAuthorizationInv
//   3. RecoveryEquivalenceInv
//   4. ClientAckDurabilityInv

module raft_integrated {
  import raft_contracts.* from "../src/raft.contracts"

  pure val ALL_NODES_LIST: List[str] = ["s1", "s2", "s3", "s4"]
  pure val ALL_NODES: Set[str] = Set("s1", "s2", "s3", "s4")
  pure val C_OLD_LIST: List[str] = ["s1", "s2", "s3"]
  pure val C_OLD: Set[str] = Set("s1", "s2", "s3")
  pure val C_NEW_LIST: List[str] = ["s2", "s3", "s4"]
  pure val C_NEW: Set[str] = Set("s2", "s3", "s4")
  pure val COMMANDS: Set[str] = Set("A", "B")
  pure val MAX_TERM: int = 3
  pure val MAX_LOG: int = 5
  pure val MAX_FAULTS: int = 2
  pure val MAX_APPLY_FAULTS: int = 1

  pure val GENESIS_CFG: ClusterConfig = {
    oldMembers: C_OLD_LIST,
    newMembers: C_OLD_LIST,
    inJoint: false,
  }
  pure val EMPTY_CFG: ClusterConfig = {
    oldMembers: [],
    newMembers: [],
    inJoint: false,
  }
  pure val JOINT_CFG: ClusterConfig = {
    oldMembers: C_OLD_LIST,
    newMembers: C_NEW_LIST,
    inJoint: true,
  }
  pure val FINAL_CFG: ClusterConfig = {
    oldMembers: C_NEW_LIST,
    newMembers: C_NEW_LIST,
    inJoint: false,
  }

  pure def localBootstrapCfg(id: str): ClusterConfig =
    if (id.in(C_OLD)) GENESIS_CFG else EMPTY_CFG

  type IndexedCmd = { index: int, command: str }
  type PendingClientProp = { index: int, term: int, command: str }
  type AckedWrite = { index: int, term: int, command: str }

  type RVReq = {
    term: int,
    from: str,
    to: str,
    lastLogIdx: int,
    lastLogTerm: int,
  }
  type RVResp = {
    term: int,
    from: str,
    to: str,
    granted: bool,
  }
  type AEReq = {
    term: int,
    from: str,
    to: str,
    prevLogIdx: int,
    prevLogTerm: int,
    entries: List[LogEntry],
    leaderCommit: int,
  }
  type AEResp = {
    term: int,
    from: str,
    to: str,
    success: bool,
    matchIdx: int,
    conflictTerm: int,
    conflictIndex: int,
  }
  type SnapReq = {
    term: int,
    from: str,
    to: str,
    lastIncludedIndex: int,
    lastIncludedTerm: int,
    snapHistory: List[IndexedCmd],
    config: ClusterConfig,
  }
  type SnapResp = {
    term: int,
    from: str,
    to: str,
    success: bool,
    matchIdx: int,
  }

  type OrigEvidence =
    | EvNone
    | EvRV
    | EvAE({ prevLogIdx: int, prevLogTerm: int, entries: List[LogEntry] })
    | EvSnap({ lastIncludedIndex: int, config: ClusterConfig })

  type OutboundBatch = {
    rvReqs: Set[RVReq],
    rvResps: Set[RVResp],
    aeReqs: Set[AEReq],
    aeResps: Set[AEResp],
    snapReqs: Set[SnapReq],
    snapResps: Set[SnapResp],
  }

  pure val EMPTY_BATCH: OutboundBatch = {
    rvReqs: Set(),
    rvResps: Set(),
    aeReqs: Set(),
    aeResps: Set(),
    snapReqs: Set(),
    snapResps: Set(),
  }

  type VolatileState = {
    role: str,
    commitIndex: int,
    config: ClusterConfig,
    lastConfigIndex: int,
    votesGranted: Set[str],
    nextIndex: str -> int,
    matchIndex: str -> int,
    catchUpRemovedPeers: str -> int,
  }

  type PendingOp = {
    nextDurable: DurableState,
    nextSnapshotHistory: List[IndexedCmd],
    nextVolatile: VolatileState,
    deferred: OutboundBatch,
    evidence: OrigEvidence,
  }

  type INode = {
    // Physical disk vs confirmed durable memory (separated to model ambiguous failures)
    disk: DurableState,
    diskSnapshotHistory: List[IndexedCmd],
    durable: DurableState,
    durableSnapshotHistory: List[IndexedCmd],
    // Three-stage DurabilityGate state
    gatePhase: GatePhase,
    applyStatus: ApplyStatus,
    hasPending: bool,
    pending: PendingOp,
    // Volatile protocol state
    role: str,
    commitIndex: int,
    lastApplied: int,
    config: ClusterConfig,
    lastConfigIndex: int,
    votesGranted: Set[str],
    nextIndex: str -> int,
    matchIndex: str -> int,
    catchUpRemovedPeers: str -> int,
    // Application state (index-preserving command history) & pending client proposals
    appliedHistory: List[IndexedCmd],
    pendingProposals: int -> PendingClientProp,
    batchNoopCommitTarget: int,
  }

  // ── Pure Helpers ─────────────────────────────────────────────

  pure def max2(a: int, b: int): int = if (a > b) a else b
  pure def min2(a: int, b: int): int = if (a < b) a else b

  pure def listToSet(xs: List[str]): Set[str] =
    xs.foldl(Set(), (acc, x) => acc.union(Set(x)))

  pure def logicalLen(d: DurableState): int =
    snapLastLogIndex(d.snapshotIndex, d.log)

  pure def logicalLastTerm(d: DurableState): int =
    snapLastLogTerm(d.snapshotIndex, d.snapshotTerm, d.log)

  pure def cfgFromPayload(p: EntryPayload): ClusterConfig = {
    oldMembers: EntryPayload_oldMembers(p),
    newMembers: EntryPayload_newMembers(p),
    inJoint: EntryPayload_inJoint(p),
  }

  pure def effectiveConfig(d: DurableState): ClusterConfig = {
    val off = lastConfigOffsetInPrefix(d.log, d.log.length())
    if (off < 0) d.snapshotConfig else cfgFromPayload(d.log[off].payload)
  }

  pure def effectiveLastConfigIndex(d: DurableState): int = {
    val off = lastConfigOffsetInPrefix(d.log, d.log.length())
    if (off < 0) d.snapshotIndex else d.snapshotIndex + off + 1
  }

  pure def allConfigMembers(cfg: ClusterConfig): Set[str] =
    if (not(cfg.inJoint)) listToSet(cfg.oldMembers)
    else listToSet(cfg.oldMembers).union(listToSet(cfg.newMembers))

  pure def isVotingMember(id: str, cfg: ClusterConfig): bool =
    isValidVotingConfig(cfg) and (
      id.in(listToSet(cfg.oldMembers)) or
      (cfg.inJoint and id.in(listToSet(cfg.newMembers)))
    )

  pure def hasVoteQuorum(votes: Set[str], cfg: ClusterConfig): bool =
    if (not(isValidVotingConfig(cfg))) false
    else {
      val oldSet = listToSet(cfg.oldMembers)
      val newSet = listToSet(cfg.newMembers)
      val oldSz = cfg.oldMembers.length()
      val newSz = if (cfg.inJoint) cfg.newMembers.length() else oldSz
      val oldVotes = votes.intersect(oldSet).size()
      val newVotes = if (cfg.inJoint) votes.intersect(newSet).size() else oldVotes
      isJointQuorum(oldVotes, oldSz, newVotes, newSz, cfg.inJoint)
    }

  pure def relMatchList(m: str -> int, members: List[str], snapIdx: int): List[int] =
    members.foldl([], (acc, id) => {
      val raw = if (id.in(m.keys())) m.get(id) else 0
      val rel = raw - snapIdx
      acc.append(if (rel > 0) rel else 0)
    })

  pure def mergeLogPure(log: List[LogEntry], prevIdx: int, entries: List[LogEntry]): List[LogEntry] = {
    val conflict = findFirstConflict(log, prevIdx, entries)
    if (conflict == entries.length()) log
    else log.slice(0, prevIdx + conflict).concat(entries.slice(conflict, entries.length()))
  }

  pure def installSnapSuffixPure(
    snapIdx: int,
    log: List[LogEntry],
    lastIncIdx: int,
    lastIncTerm: int,
  ): List[LogEntry] = {
    val total = snapIdx + log.length()
    if (lastIncIdx <= total and log[lastIncIdx - snapIdx - 1].term == lastIncTerm) {
      log.slice(lastIncIdx - snapIdx, log.length())
    } else {
      []
    }
  }

  pure def computeConflictHint(d: DurableState, prevLogIdx: int): { conflictTerm: int, conflictIndex: int } = {
    val lastIdx = logicalLen(d)
    if (prevLogIdx <= lastIdx and prevLogIdx > d.snapshotIndex) {
      val ct = snapTermAt(d.snapshotIndex, d.snapshotTerm, d.log, prevLogIdx)
      val firstIdx = (d.snapshotIndex + 1).to(prevLogIdx).fold(prevLogIdx, (best, k) =>
        if (k < best and k.to(prevLogIdx).forall(j => snapTermAt(d.snapshotIndex, d.snapshotTerm, d.log, j) == ct)) k
        else best
      )
      { conflictTerm: ct, conflictIndex: max2(1, firstIdx) }
    } else {
      { conflictTerm: 0, conflictIndex: max2(1, lastIdx + 1) }
    }
  }

  pure def ensurePeerNext(m: str -> int, peer: str, fallback: int): str -> int =
    if (peer.in(m.keys())) m else m.put(peer, fallback)

  pure def ensurePeerMatch(m: str -> int, peer: str, selfId: str, selfLast: int): str -> int =
    if (peer.in(m.keys())) m else m.put(peer, if (peer == selfId) selfLast else 0)

  pure def ensureMembersTracked(
    selfId: str,
    members: Set[str],
    lastIdx: int,
    nextM: str -> int,
    matchM: str -> int,
  ): { nextIndex: str -> int, matchIndex: str -> int } = {
    val n2 = members.fold(nextM, (acc, m) => ensurePeerNext(acc, m, lastIdx + 1))
    val m2 = members.fold(matchM, (acc, m) => ensurePeerMatch(acc, m, selfId, lastIdx))
    { nextIndex: n2, matchIndex: m2 }
  }

  pure def buildRepForPeer(
    selfId: str,
    d: DurableState,
    snapHist: List[IndexedCmd],
    commitIdx: int,
    nextM: str -> int,
    peer: str,
  ): OutboundBatch = {
    val nextIdx = if (peer.in(nextM.keys())) nextM.get(peer) else 1
    if (nextIdx <= d.snapshotIndex) {
      val sr: SnapReq = {
        term: d.currentTerm,
        from: selfId,
        to: peer,
        lastIncludedIndex: d.snapshotIndex,
        lastIncludedTerm: d.snapshotTerm,
        snapHistory: snapHist,
        config: d.snapshotConfig,
      }
      { ...EMPTY_BATCH, snapReqs: Set(sr) }
    } else {
      val prevLogIdx = nextIdx - 1
      val prevLogTerm = snapTermAt(d.snapshotIndex, d.snapshotTerm, d.log, prevLogIdx)
      val sliceStart = prevLogIdx - d.snapshotIndex
      val entries = d.log.slice(sliceStart, d.log.length())
      val ar: AEReq = {
        term: d.currentTerm,
        from: selfId,
        to: peer,
        prevLogIdx: prevLogIdx,
        prevLogTerm: prevLogTerm,
        entries: entries,
        leaderCommit: commitIdx,
      }
      { ...EMPTY_BATCH, aeReqs: Set(ar) }
    }
  }

  pure def mergeBatches(a: OutboundBatch, b: OutboundBatch): OutboundBatch = {
    rvReqs: a.rvReqs.union(b.rvReqs),
    rvResps: a.rvResps.union(b.rvResps),
    aeReqs: a.aeReqs.union(b.aeReqs),
    aeResps: a.aeResps.union(b.aeResps),
    snapReqs: a.snapReqs.union(b.snapReqs),
    snapResps: a.snapResps.union(b.snapResps),
  }

  pure def broadcastRep(
    selfId: str,
    d: DurableState,
    snapHist: List[IndexedCmd],
    commitIdx: int,
    cfg: ClusterConfig,
    nextM: str -> int,
    catchUp: str -> int,
  ): OutboundBatch = {
    val targets = allConfigMembers(cfg).union(catchUp.keys()).exclude(Set(selfId))
    targets.fold(EMPTY_BATCH, (acc, peer) =>
      mergeBatches(acc, buildRepForPeer(selfId, d, snapHist, commitIdx, nextM, peer))
    )
  }

  pure def authorizedBatchOf(
    phase: GatePhase,
    d: DurableState,
    commitIdx: int,
    batch: OutboundBatch,
    ev: OrigEvidence,
  ): OutboundBatch =
    if (phase != "ready") EMPTY_BATCH
    else {
      rvReqs: batch.rvReqs.filter(m => m.term == d.currentTerm),
      rvResps: batch.rvResps.filter(m => canSendVoteResponse(phase, d, m.term, m.to, m.granted)),
      aeReqs: batch.aeReqs.filter(m => m.term == d.currentTerm),
      aeResps: batch.aeResps.filter(m => match ev {
        | EvAE(e) => canSendAppendResponse(phase, d, e.prevLogIdx, e.prevLogTerm, e.entries, m.term, m.success, m.matchIdx)
        | _ => false
      }),
      snapReqs: batch.snapReqs.filter(m => m.term == d.currentTerm),
      snapResps: batch.snapResps.filter(m => match ev {
        | EvSnap(e) => canSendInstallSnapshotResponse(phase, d, commitIdx, e.lastIncludedIndex, e.config, m.term, m.success, m.matchIdx)
        | _ => false
      }),
    }

  pure def batchAuthorized(
    phase: GatePhase,
    d: DurableState,
    commitIdx: int,
    batch: OutboundBatch,
    ev: OrigEvidence,
  ): bool = {
    val ok = authorizedBatchOf(phase, d, commitIdx, batch, ev)
    phase == "ready" and
    batch.rvReqs.subseteq(ok.rvReqs) and
    batch.rvResps.subseteq(ok.rvResps) and
    batch.aeReqs.subseteq(ok.aeReqs) and
    batch.aeResps.subseteq(ok.aeResps) and
    batch.snapReqs.subseteq(ok.snapReqs) and
    batch.snapResps.subseteq(ok.snapResps)
  }

  // Exact §8 prior-term recovery witness: `commitIndex` advances to a current-term
  // `NoOp` entry at `newC` that commits at least one strictly prior-term entry in `(oldC+1)..(newC-1)`.
  pure def isNoopRecoveringPriorCommit(d: DurableState, oldC: int, newC: int): bool =
    newC > oldC and
    newC > d.snapshotIndex and
    newC <= logicalLen(d) and
    d.log[newC - d.snapshotIndex - 1].term == d.currentTerm and
    EntryPayload_is_noop(d.log[newC - d.snapshotIndex - 1].payload) and
    (oldC + 1).to(newC - 1).exists(idx =>
      idx > d.snapshotIndex and
      idx <= logicalLen(d) and
      d.log[idx - d.snapshotIndex - 1].term < d.currentTerm
    )

  pure def logicalTermAt(d: DurableState, gc: int -> LogEntry, k: int): int =
    if (k > d.snapshotIndex) d.log[k - d.snapshotIndex - 1].term
    else if (k == d.snapshotIndex) d.snapshotTerm
    else if (k.in(gc.keys())) gc.get(k).term
    else -1

  pure def logicalEntriesAgreeAt(
    da: DurableState,
    db: DurableState,
    gc: int -> LogEntry,
    k: int,
  ): bool =
    if (k > da.snapshotIndex and k > db.snapshotIndex)
      logEntryEquals(da.log[k - da.snapshotIndex - 1], db.log[k - db.snapshotIndex - 1])
    else if (k > da.snapshotIndex)
      k.in(gc.keys()) and logEntryEquals(da.log[k - da.snapshotIndex - 1], gc.get(k))
    else if (k > db.snapshotIndex)
      k.in(gc.keys()) and logEntryEquals(db.log[k - db.snapshotIndex - 1], gc.get(k))
    else
      k.in(gc.keys())

  // Step-down to follower (keeps durable untouched; used when removed leader commits C_new)
  pure def stepDownVolatile(cfg: ClusterConfig, lastCfgIdx: int, commitIdx: int): VolatileState = {
    role: "follower",
    commitIndex: commitIdx,
    config: cfg,
    lastConfigIndex: lastCfgIdx,
    votesGranted: Set(),
    nextIndex: Map(),
    matchIndex: Map(),
    catchUpRemovedPeers: Map(),
  }

  // Exact mirror of `RaftNode.advanceLeaderCommit()` (including C_old,new -> C_new auto-append & removed leader step-down)
  pure def runAdvanceLeaderCommit(
    selfId: str,
    d: DurableState,
    snapHist: List[IndexedCmd],
    v: VolatileState,
  ): { durable: DurableState, volatile: VolatileState, batch: OutboundBatch } = {
    if (v.role != "leader" or not(isValidVotingConfig(v.config))) {
      { durable: d, volatile: v, batch: EMPTY_BATCH }
    } else {
      val selfLast = logicalLen(d)
      val m1 = v.matchIndex.put(selfId, selfLast)
      val oldM = relMatchList(m1, v.config.oldMembers, d.snapshotIndex)
      val oldSz = v.config.oldMembers.length()
      val newM = if (v.config.inJoint) relMatchList(m1, v.config.newMembers, d.snapshotIndex) else oldM
      val newSz = if (v.config.inJoint) v.config.newMembers.length() else oldSz
      val relCommit = max2(0, v.commitIndex - d.snapshotIndex)
      val nextRel = computeJointCommitIndex(d.log, oldM, oldSz, newM, newSz, v.config.inJoint, d.currentTerm, relCommit)
      val nextCommit = d.snapshotIndex + nextRel
      if (nextCommit <= v.commitIndex) {
        { durable: d, volatile: { ...v, matchIndex: m1 }, batch: EMPTY_BATCH }
      } else if (v.config.inJoint and nextCommit >= v.lastConfigIndex) {
        // Raft §6: Once C_old,new commits, leader automatically appends C_new!
        val prevMembers = allConfigMembers(v.config)
        val finalCfg: ClusterConfig = {
          oldMembers: v.config.newMembers,
          newMembers: v.config.newMembers,
          inJoint: false,
        }
        val finalPayload: EntryPayload = Config({
          oldMembers: finalCfg.oldMembers,
          newMembers: finalCfg.newMembers,
          inJoint: false,
        })
        val d2: DurableState = { ...d, log: d.log.append({ term: d.currentTerm, payload: finalPayload }) }
        val cfg2 = effectiveConfig(d2)
        val lastCfg2 = effectiveLastConfigIndex(d2)
        val cNewIdx = logicalLen(d2)
        val m2 = m1.put(selfId, cNewIdx)
        val removed = prevMembers.filter(p => p != selfId and not(isVotingMember(p, cfg2)))
        val catch2 = removed.fold(v.catchUpRemovedPeers, (acc, p) => acc.put(p, cNewIdx))
        val trackTargets = allConfigMembers(cfg2).union(removed)
        val tracked = ensureMembersTracked(selfId, trackTargets, cNewIdx, v.nextIndex, m2)
        val v2: VolatileState = {
          ...v,
          commitIndex: nextCommit,
          config: cfg2,
          lastConfigIndex: lastCfg2,
          nextIndex: tracked.nextIndex,
          matchIndex: tracked.matchIndex,
          catchUpRemovedPeers: catch2,
        }
        val b = broadcastRep(selfId, d2, snapHist, nextCommit, cfg2, tracked.nextIndex, catch2)
        { durable: d2, volatile: v2, batch: b }
      } else if (not(v.config.inJoint) and nextCommit >= v.lastConfigIndex and not(isVotingMember(selfId, v.config))) {
        // Raft §6: Removed leader notifies C_new members of committed C_new, then steps down!
        val b = broadcastRep(selfId, d, snapHist, nextCommit, v.config, v.nextIndex, v.catchUpRemovedPeers)
        val v2 = stepDownVolatile(v.config, v.lastConfigIndex, nextCommit)
        { durable: d, volatile: v2, batch: b }
      } else {
        val v2: VolatileState = { ...v, commitIndex: nextCommit, matchIndex: m1 }
        val b = broadcastRep(selfId, d, snapHist, nextCommit, v.config, v.nextIndex, v.catchUpRemovedPeers)
        { durable: d, volatile: v2, batch: b }
      }
    }
  }

  pure def nodeVolatile(n: INode): VolatileState = {
    role: n.role,
    commitIndex: n.commitIndex,
    config: n.config,
    lastConfigIndex: n.lastConfigIndex,
    votesGranted: n.votesGranted,
    nextIndex: n.nextIndex,
    matchIndex: n.matchIndex,
    catchUpRemovedPeers: n.catchUpRemovedPeers,
  }

  pure def applyVolatile(n: INode, v: VolatileState): INode = {
    ...n,
    role: v.role,
    commitIndex: v.commitIndex,
    config: v.config,
    lastConfigIndex: v.lastConfigIndex,
    votesGranted: v.votesGranted,
    nextIndex: v.nextIndex,
    matchIndex: v.matchIndex,
    catchUpRemovedPeers: v.catchUpRemovedPeers,
  }

  pure def dummyPending(d: DurableState): PendingOp = {
    nextDurable: d,
    nextSnapshotHistory: [],
    nextVolatile: stepDownVolatile(d.snapshotConfig, 0, 0),
    deferred: EMPTY_BATCH,
    evidence: EvNone,
  }

  pure def initNodeFor(id: str): INode = {
    val bootCfg = localBootstrapCfg(id)
    val d: DurableState = {
      currentTerm: 0,
      votedFor: "",
      snapshotIndex: 0,
      snapshotTerm: 0,
      snapshotData: "",
      snapshotConfig: bootCfg,
      log: [],
    }
    {
      disk: d,
      diskSnapshotHistory: [],
      durable: d,
      durableSnapshotHistory: [],
      gatePhase: "ready",
      applyStatus: "synced",
      hasPending: false,
      pending: dummyPending(d),
      role: "follower",
      commitIndex: 0,
      lastApplied: 0,
      config: bootCfg,
      lastConfigIndex: 0,
      votesGranted: Set(),
      nextIndex: Map(),
      matchIndex: Map(),
      catchUpRemovedPeers: Map(),
      appliedHistory: [],
      pendingProposals: Map(),
      batchNoopCommitTarget: 0,
    }
  }

  pure def rebootNodeFromDisk(n: INode, diskD: DurableState, diskSnapHist: List[IndexedCmd]): INode = {
    val cfg = effectiveConfig(diskD)
    val lastCfg = effectiveLastConfigIndex(diskD)
    {
      disk: diskD,
      diskSnapshotHistory: diskSnapHist,
      durable: diskD,
      durableSnapshotHistory: diskSnapHist,
      gatePhase: "ready",
      applyStatus: deriveApplyStatus(diskD.snapshotIndex, 0),
      hasPending: false,
      pending: dummyPending(diskD),
      role: "follower",
      commitIndex: diskD.snapshotIndex,
      lastApplied: 0,
      config: cfg,
      lastConfigIndex: lastCfg,
      votesGranted: Set(),
      nextIndex: Map(),
      matchIndex: Map(),
      catchUpRemovedPeers: Map(),
      appliedHistory: [],
      pendingProposals: Map(),
      batchNoopCommitTarget: 0,
    }
  }

  // Global committed log & recovery oracle helpers
  pure def recordCommitted(
    m: int -> LogEntry,
    d: DurableState,
    oldC: int,
    newC: int,
  ): int -> LogEntry =
    (oldC + 1).to(newC).fold(m, (acc, idx) =>
      if (idx <= d.snapshotIndex or idx > logicalLen(d) or idx.in(acc.keys())) acc
      else acc.put(idx, d.log[idx - d.snapshotIndex - 1])
    )

  pure def recordCommittedTerms(
    m: int -> int,
    d: DurableState,
    oldC: int,
    newC: int,
  ): int -> int =
    (oldC + 1).to(newC).fold(m, (acc, idx) =>
      if (idx <= d.snapshotIndex or idx > logicalLen(d) or idx.in(acc.keys())) acc
      else acc.put(idx, d.currentTerm)
    )

  pure def hasCommitConflict(
    m: int -> LogEntry,
    d: DurableState,
    oldC: int,
    newC: int,
  ): bool =
    (oldC + 1).to(newC).exists(idx =>
      idx > d.snapshotIndex and idx <= logicalLen(d) and idx.in(m.keys()) and not(logEntryEquals(m.get(idx), d.log[idx - d.snapshotIndex - 1]))
    )

  pure def extractHistoryFromGlobal(m: int -> LogEntry, upTo: int): List[IndexedCmd] =
    if (upTo < 1) []
    else range(1, upTo + 1).foldl([], (acc, idx) =>
      if (idx.in(m.keys()) and EntryPayload_is_command(m.get(idx).payload))
        acc.append({ index: idx, command: EntryPayload_command(m.get(idx).payload) })
      else acc
    )

  pure def foldConfigFromGlobal(base: ClusterConfig, m: int -> LogEntry, upTo: int): ClusterConfig =
    if (upTo < 1) base
    else range(1, upTo + 1).foldl(base, (acc, idx) =>
      if (idx.in(m.keys()) and EntryPayload_is_config(m.get(idx).payload))
        cfgFromPayload(m.get(idx).payload)
      else acc
    )

  // ── State Variables ──────────────────────────────────────────

  var nodes: str -> INode
  var rvReqs: Set[RVReq]
  var rvResps: Set[RVResp]
  var aeReqs: Set[AEReq]
  var aeResps: Set[AEResp]
  var snapReqs: Set[SnapReq]
  var snapResps: Set[SnapResp]

  // Ghost verification state
  var leadersByTerm: int -> Set[str]
  var globalCommitted: int -> LogEntry
  var globalCommittedTerm: int -> int
  var commitConflict: bool
  var authOk: bool
  var authorizedRVReqs: Set[RVReq]
  var authorizedRVResps: Set[RVResp]
  var authorizedAEReqs: Set[AEReq]
  var authorizedAEResps: Set[AEResp]
  var authorizedSnapReqs: Set[SnapReq]
  var authorizedSnapResps: Set[SnapResp]
  var ackedClientWrites: Set[AckedWrite]
  var faultsLeft: int
  var applyFaultsLeft: int

  // 11 Mandatory Non-Vacuity Witnesses (DESIGN_VERIFICATION.md §5.2)
  var persistFailKeepOldWitness: bool
  var ambiguousPersistRecoverNewWitness: bool
  var crashBeforeConfirmWitness: bool
  var immediateHeartbeatCommitWitness: bool
  var compactAfterApplyWitness: bool
  var installSnapshotOnJoinerBeforeConfigWitness: bool
  var joinerRefusesEmptyCompactWitness: bool
  var reconfigCompleteWitness: bool
  var noopRecoversPriorCommitWitness: bool
  var batchApplyWithNoOpWitness: bool
  var clientAckWitness: bool

  // ── Helper Actions to Keep Transitions Concise ───────────────

  action keepWitnesses: bool = all {
    persistFailKeepOldWitness' = persistFailKeepOldWitness,
    ambiguousPersistRecoverNewWitness' = ambiguousPersistRecoverNewWitness,
    crashBeforeConfirmWitness' = crashBeforeConfirmWitness,
    immediateHeartbeatCommitWitness' = immediateHeartbeatCommitWitness,
    compactAfterApplyWitness' = compactAfterApplyWitness,
    installSnapshotOnJoinerBeforeConfigWitness' = installSnapshotOnJoinerBeforeConfigWitness,
    joinerRefusesEmptyCompactWitness' = joinerRefusesEmptyCompactWitness,
    reconfigCompleteWitness' = reconfigCompleteWitness,
    noopRecoversPriorCommitWitness' = noopRecoversPriorCommitWitness,
    batchApplyWithNoOpWitness' = batchApplyWithNoOpWitness,
    clientAckWitness' = clientAckWitness,
  }

  action keepAuthorized: bool = all {
    authorizedRVReqs' = authorizedRVReqs,
    authorizedRVResps' = authorizedRVResps,
    authorizedAEReqs' = authorizedAEReqs,
    authorizedAEResps' = authorizedAEResps,
    authorizedSnapReqs' = authorizedSnapReqs,
    authorizedSnapResps' = authorizedSnapResps,
  }

  action recordAuthorizedBatch(
    phase: GatePhase,
    d: DurableState,
    commitIdx: int,
    batch: OutboundBatch,
    ev: OrigEvidence,
  ): bool = {
    val ok = authorizedBatchOf(phase, d, commitIdx, batch, ev)
    all {
      authOk' = (authOk and batchAuthorized(phase, d, commitIdx, batch, ev)),
      authorizedRVReqs' = authorizedRVReqs.union(ok.rvReqs),
      authorizedRVResps' = authorizedRVResps.union(ok.rvResps),
      authorizedAEReqs' = authorizedAEReqs.union(ok.aeReqs),
      authorizedAEResps' = authorizedAEResps.union(ok.aeResps),
      authorizedSnapReqs' = authorizedSnapReqs.union(ok.snapReqs),
      authorizedSnapResps' = authorizedSnapResps.union(ok.snapResps),
    }
  }

  action keepGhost: bool = all {
    leadersByTerm' = leadersByTerm,
    globalCommitted' = globalCommitted,
    globalCommittedTerm' = globalCommittedTerm,
    commitConflict' = commitConflict,
    authOk' = authOk,
    keepAuthorized,
    ackedClientWrites' = ackedClientWrites,
    faultsLeft' = faultsLeft,
    applyFaultsLeft' = applyFaultsLeft,
  }

  action keepNetwork: bool = all {
    rvReqs' = rvReqs,
    rvResps' = rvResps,
    aeReqs' = aeReqs,
    aeResps' = aeResps,
    snapReqs' = snapReqs,
    snapResps' = snapResps,
  }

  action init = all {
    nodes' = ALL_NODES.mapBy(id => initNodeFor(id)),
    rvReqs' = Set(),
    rvResps' = Set(),
    aeReqs' = Set(),
    aeResps' = Set(),
    snapReqs' = Set(),
    snapResps' = Set(),
    leadersByTerm' = Map(),
    globalCommitted' = Map(),
    globalCommittedTerm' = Map(),
    commitConflict' = false,
    authOk' = true,
    authorizedRVReqs' = Set(),
    authorizedRVResps' = Set(),
    authorizedAEReqs' = Set(),
    authorizedAEResps' = Set(),
    authorizedSnapReqs' = Set(),
    authorizedSnapResps' = Set(),
    ackedClientWrites' = Set(),
    faultsLeft' = MAX_FAULTS,
    applyFaultsLeft' = MAX_APPLY_FAULTS,
    persistFailKeepOldWitness' = false,
    ambiguousPersistRecoverNewWitness' = false,
    crashBeforeConfirmWitness' = false,
    immediateHeartbeatCommitWitness' = false,
    compactAfterApplyWitness' = false,
    installSnapshotOnJoinerBeforeConfigWitness' = false,
    joinerRefusesEmptyCompactWitness' = false,
    reconfigCompleteWitness' = false,
    noopRecoversPriorCommitWitness' = false,
    batchApplyWithNoOpWitness' = false,
    clientAckWitness' = false,
  }

  // ── 1. Timeout / Start Election (Stage 1 -> Path 2B awaiting_persist) ──

  action timeout(id: str): bool = {
    val n = nodes.get(id)
    val nextTerm = n.durable.currentTerm + 1
    val dNext: DurableState = { ...n.durable, currentTerm: nextTerm, votedFor: id }
    val peers = allConfigMembers(n.config).exclude(Set(id))
    val lastIdx = logicalLen(dNext)
    val lastTerm = logicalLastTerm(dNext)
    val reqs = peers.map(p => {
      term: nextTerm, from: id, to: p, lastLogIdx: lastIdx, lastLogTerm: lastTerm
    })
    val vNext: VolatileState = {
      role: "candidate",
      commitIndex: n.commitIndex,
      config: n.config,
      lastConfigIndex: n.lastConfigIndex,
      votesGranted: Set(id),
      nextIndex: n.nextIndex,
      matchIndex: n.matchIndex,
      catchUpRemovedPeers: n.catchUpRemovedPeers,
    }
    val nextPhase = nextGatePhaseOnPropose(n.gatePhase, n.durable, dNext)
    all {
      id.in(ALL_NODES),
      n.role != "leader",
      canStartTransition(n.gatePhase),
      isVotingMember(id, n.config),
      n.durable.currentTerm < MAX_TERM,
      logicalLen(n.durable) + (if (n.config.inJoint) 2 else 1) <= MAX_LOG,
      nextPhase == "awaiting_persist",
      val pend: PendingOp = {
        nextDurable: dNext,
        nextSnapshotHistory: n.durableSnapshotHistory,
        nextVolatile: vNext,
        deferred: { ...EMPTY_BATCH, rvReqs: reqs },
        evidence: EvNone,
      }
      all {
        nodes' = nodes.set(id, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
        keepNetwork,
        keepGhost,
        keepWitnesses,
      },
    }
  }

  // ── 2. Stage 2B Persist Success (`storage.save` -> `confirmPersist()`) ──

  action persistOk(id: str): bool = {
    val n = nodes.get(id)
    val p = n.pending
    val dNew = p.nextDurable
    val vNew = p.nextVolatile
    val stNew = deriveApplyStatus(dNew.snapshotIndex, n.lastApplied)
    val b = p.deferred
    val becameLeader = n.role != "leader" and vNew.role == "leader"
    val prevLeaders = if (dNew.currentTerm.in(leadersByTerm.keys())) leadersByTerm.get(dNew.currentTerm) else Set()
    val newConf = hasCommitConflict(globalCommitted, dNew, n.commitIndex, vNew.commitIndex)
    val snapOnJoiner =
      dNew.snapshotIndex > n.durable.snapshotIndex and not(isValidVotingConfig(n.config))
    val reconfigDone =
      not(vNew.config.inJoint) and
      listToSet(vNew.config.oldMembers) == C_NEW and
      vNew.commitIndex >= vNew.lastConfigIndex
    val recoveredPrior =
      dNew.snapshotIndex == n.durable.snapshotIndex and
      isNoopRecoveringPriorCommit(dNew, n.commitIndex, vNew.commitIndex)
    all {
      id.in(ALL_NODES),
      canConfirmPersist(n.gatePhase),
      n.hasPending,
      val nNew: INode = {
        ...applyVolatile(n, vNew),
        disk: dNew,
        diskSnapshotHistory: p.nextSnapshotHistory,
        durable: dNew,
        durableSnapshotHistory: p.nextSnapshotHistory,
        gatePhase: "ready",
        applyStatus: stNew,
        hasPending: false,
        pending: dummyPending(dNew),
      }
      all {
        nodes' = nodes.set(id, nNew),
        rvReqs' = rvReqs.union(b.rvReqs),
        rvResps' = rvResps.union(b.rvResps),
        aeReqs' = aeReqs.union(b.aeReqs),
        aeResps' = aeResps.union(b.aeResps),
        snapReqs' = snapReqs.union(b.snapReqs),
        snapResps' = snapResps.union(b.snapResps),
        leadersByTerm' = if (becameLeader) leadersByTerm.put(dNew.currentTerm, prevLeaders.union(Set(id))) else leadersByTerm,
        globalCommitted' = recordCommitted(globalCommitted, dNew, n.commitIndex, vNew.commitIndex),
        globalCommittedTerm' = recordCommittedTerms(globalCommittedTerm, dNew, n.commitIndex, vNew.commitIndex),
        commitConflict' = (commitConflict or newConf),
        recordAuthorizedBatch("ready", dNew, vNew.commitIndex, b, p.evidence),
        ackedClientWrites' = ackedClientWrites,
        faultsLeft' = faultsLeft,
        applyFaultsLeft' = applyFaultsLeft,
        persistFailKeepOldWitness' = persistFailKeepOldWitness,
        ambiguousPersistRecoverNewWitness' = ambiguousPersistRecoverNewWitness,
        crashBeforeConfirmWitness' = crashBeforeConfirmWitness,
        immediateHeartbeatCommitWitness' = immediateHeartbeatCommitWitness,
        compactAfterApplyWitness' = compactAfterApplyWitness,
        installSnapshotOnJoinerBeforeConfigWitness' = (installSnapshotOnJoinerBeforeConfigWitness or snapOnJoiner),
        joinerRefusesEmptyCompactWitness' = joinerRefusesEmptyCompactWitness,
        reconfigCompleteWitness' = (reconfigCompleteWitness or reconfigDone),
        noopRecoversPriorCommitWitness' = (noopRecoversPriorCommitWitness or recoveredPrior),
        batchApplyWithNoOpWitness' = batchApplyWithNoOpWitness,
        clientAckWitness' = clientAckWitness,
      },
    }
  }

  // ── 3. Stage 2B Persist Failure (`failPersist()`, pre- or post-rename EIO!) ──

  action persistFail(id: str, diskWroteNew: bool): bool = {
    val n = nodes.get(id)
    val p = n.pending
    all {
      id.in(ALL_NODES),
      faultsLeft > 0,
      canFailPersist(n.gatePhase),
      n.hasPending,
      val nextDisk = if (diskWroteNew) p.nextDurable else n.disk
      val nextDiskHist = if (diskWroteNew) p.nextSnapshotHistory else n.diskSnapshotHistory
      val nHalted: INode = {
        ...n,
        disk: nextDisk,
        diskSnapshotHistory: nextDiskHist,
        gatePhase: "halted",
        hasPending: false,
        pending: dummyPending(n.durable),
        pendingProposals: Map(),
      }
      all {
        nodes' = nodes.set(id, nHalted),
        keepNetwork,
        leadersByTerm' = leadersByTerm,
        globalCommitted' = globalCommitted,
        globalCommittedTerm' = globalCommittedTerm,
        commitConflict' = commitConflict,
        authOk' = authOk,
        keepAuthorized,
        ackedClientWrites' = ackedClientWrites,
        faultsLeft' = faultsLeft - 1,
        applyFaultsLeft' = applyFaultsLeft,
        persistFailKeepOldWitness' = (persistFailKeepOldWitness or not(diskWroteNew)),
        ambiguousPersistRecoverNewWitness' = ambiguousPersistRecoverNewWitness,
        crashBeforeConfirmWitness' = crashBeforeConfirmWitness,
        immediateHeartbeatCommitWitness' = immediateHeartbeatCommitWitness,
        compactAfterApplyWitness' = compactAfterApplyWitness,
        installSnapshotOnJoinerBeforeConfigWitness' = installSnapshotOnJoinerBeforeConfigWitness,
        joinerRefusesEmptyCompactWitness' = joinerRefusesEmptyCompactWitness,
        reconfigCompleteWitness' = reconfigCompleteWitness,
        noopRecoversPriorCommitWitness' = noopRecoversPriorCommitWitness,
        batchApplyWithNoOpWitness' = batchApplyWithNoOpWitness,
        clientAckWitness' = clientAckWitness,
      },
    }
  }

  // ── 4. Crash During awaiting_persist (Before confirmPersist() Runs!) ──

  action crashBeforeConfirm(id: str, diskWroteNew: bool): bool = {
    val n = nodes.get(id)
    val p = n.pending
    all {
      id.in(ALL_NODES),
      faultsLeft > 0,
      n.gatePhase == "awaiting_persist",
      n.hasPending,
      val diskD = if (diskWroteNew) p.nextDurable else n.disk
      val diskHist = if (diskWroteNew) p.nextSnapshotHistory else n.diskSnapshotHistory
      all {
        nodes' = nodes.set(id, rebootNodeFromDisk(n, diskD, diskHist)),
        keepNetwork,
        leadersByTerm' = leadersByTerm,
        globalCommitted' = globalCommitted,
        globalCommittedTerm' = globalCommittedTerm,
        commitConflict' = commitConflict,
        authOk' = authOk,
        keepAuthorized,
        ackedClientWrites' = ackedClientWrites,
        faultsLeft' = faultsLeft - 1,
        applyFaultsLeft' = applyFaultsLeft,
        persistFailKeepOldWitness' = persistFailKeepOldWitness,
        ambiguousPersistRecoverNewWitness' = (ambiguousPersistRecoverNewWitness or diskWroteNew),
        crashBeforeConfirmWitness' = true,
        immediateHeartbeatCommitWitness' = immediateHeartbeatCommitWitness,
        compactAfterApplyWitness' = compactAfterApplyWitness,
        installSnapshotOnJoinerBeforeConfigWitness' = installSnapshotOnJoinerBeforeConfigWitness,
        joinerRefusesEmptyCompactWitness' = joinerRefusesEmptyCompactWitness,
        reconfigCompleteWitness' = reconfigCompleteWitness,
        noopRecoversPriorCommitWitness' = noopRecoversPriorCommitWitness,
        batchApplyWithNoOpWitness' = batchApplyWithNoOpWitness,
        clientAckWitness' = clientAckWitness,
      },
    }
  }

  // ── 5. Crash & Recover Strictly from Disk (Recovering Halted Costs 0 Faults) ──

  action crashAndRecover(id: str): bool = {
    val n = nodes.get(id)
    val isHalted = n.gatePhase == "halted"
    val recoveredAmbiguousNew =
      isHalted and not(durableEquals(n.durable, n.disk))
    val nontrivialHealthyCrash =
      n.gatePhase == "ready" and faultsLeft > 0 and (n.role != "follower" or logicalLen(n.disk) > 0)
    all {
      id.in(ALL_NODES),
      isHalted or nontrivialHealthyCrash,
      nodes' = nodes.set(id, rebootNodeFromDisk(n, n.disk, n.diskSnapshotHistory)),
      keepNetwork,
      leadersByTerm' = leadersByTerm,
      globalCommitted' = globalCommitted,
      globalCommittedTerm' = globalCommittedTerm,
      commitConflict' = commitConflict,
      authOk' = authOk,
      keepAuthorized,
      ackedClientWrites' = ackedClientWrites,
      faultsLeft' = if (isHalted) faultsLeft else faultsLeft - 1,
      applyFaultsLeft' = applyFaultsLeft,
      persistFailKeepOldWitness' = persistFailKeepOldWitness,
      ambiguousPersistRecoverNewWitness' = (ambiguousPersistRecoverNewWitness or recoveredAmbiguousNew),
      crashBeforeConfirmWitness' = crashBeforeConfirmWitness,
      immediateHeartbeatCommitWitness' = immediateHeartbeatCommitWitness,
      compactAfterApplyWitness' = compactAfterApplyWitness,
      installSnapshotOnJoinerBeforeConfigWitness' = installSnapshotOnJoinerBeforeConfigWitness,
      joinerRefusesEmptyCompactWitness' = joinerRefusesEmptyCompactWitness,
      reconfigCompleteWitness' = reconfigCompleteWitness,
      noopRecoversPriorCommitWitness' = noopRecoversPriorCommitWitness,
      batchApplyWithNoOpWitness' = batchApplyWithNoOpWitness,
      clientAckWitness' = clientAckWitness,
    }
  }

  // ── 6. Deliver RequestVoteReq (Path 2A or Path 2B) ──

  action deliverRVReq(req: RVReq): bool = {
    val n = nodes.get(req.to)
    val upToDate = isLogUpToDate(req.lastLogTerm, req.lastLogIdx, logicalLastTerm(n.durable), logicalLen(n.durable))
    val grant =
      req.term >= n.durable.currentTerm and
      (req.term > n.durable.currentTerm or n.durable.votedFor == "" or n.durable.votedFor == req.from) and
      upToDate
    val stepped = req.term > n.durable.currentTerm
    val d1 = if (stepped) { ...n.durable, currentTerm: req.term, votedFor: "" } else n.durable
    val d2 = if (grant) { ...d1, votedFor: req.from } else d1
    val v1 = if (stepped) stepDownVolatile(n.config, n.lastConfigIndex, n.commitIndex) else nodeVolatile(n)
    val v2 = if (grant) { ...v1, role: "follower" } else v1
    val resp: RVResp = { term: d2.currentTerm, from: req.to, to: req.from, granted: grant }
    val batch: OutboundBatch = { ...EMPTY_BATCH, rvResps: Set(resp) }
    val nextPhase = nextGatePhaseOnPropose(n.gatePhase, n.durable, d2)
    all {
      req.in(rvReqs),
      canStartTransition(n.gatePhase),
      if (nextPhase == "ready") {
        all {
          nodes' = nodes.set(req.to, applyVolatile(n, v2)),
          rvReqs' = rvReqs.exclude(Set(req)),
          rvResps' = rvResps.union(Set(resp)),
          aeReqs' = aeReqs,
          aeResps' = aeResps,
          snapReqs' = snapReqs,
          snapResps' = snapResps,
          leadersByTerm' = leadersByTerm,
          globalCommitted' = globalCommitted,
          globalCommittedTerm' = globalCommittedTerm,
          commitConflict' = commitConflict,
          recordAuthorizedBatch("ready", d2, v2.commitIndex, batch, EvRV),
          ackedClientWrites' = ackedClientWrites,
          faultsLeft' = faultsLeft,
          applyFaultsLeft' = applyFaultsLeft,
          keepWitnesses,
        }
      } else {
        val pend: PendingOp = {
          nextDurable: d2,
          nextSnapshotHistory: n.durableSnapshotHistory,
          nextVolatile: v2,
          deferred: batch,
          evidence: EvRV,
        }
        all {
          nodes' = nodes.set(req.to, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
          rvReqs' = rvReqs.exclude(Set(req)),
          rvResps' = rvResps,
          aeReqs' = aeReqs,
          aeResps' = aeResps,
          snapReqs' = snapReqs,
          snapResps' = snapResps,
          keepGhost,
          keepWitnesses,
        }
      }
    }
  }

  // ── 7. Deliver RequestVoteResp (Step Down, Tally Vote, or Win + Append §8 NoOp) ──

  action deliverRVResp(resp: RVResp): bool = {
    val n = nodes.get(resp.to)
    all {
      resp.in(rvResps),
      canStartTransition(n.gatePhase),
      if (resp.term > n.durable.currentTerm) {
        val dNext = { ...n.durable, currentTerm: resp.term, votedFor: "" }
        val vNext = stepDownVolatile(n.config, n.lastConfigIndex, n.commitIndex)
        val pend: PendingOp = {
          nextDurable: dNext,
          nextSnapshotHistory: n.durableSnapshotHistory,
          nextVolatile: vNext,
          deferred: EMPTY_BATCH,
          evidence: EvNone,
        }
        all {
          nodes' = nodes.set(resp.to, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
          rvReqs' = rvReqs,
          rvResps' = rvResps.exclude(Set(resp)),
          aeReqs' = aeReqs,
          aeResps' = aeResps,
          snapReqs' = snapReqs,
          snapResps' = snapResps,
          keepGhost,
          keepWitnesses,
        }
      } else if (n.role == "candidate" and resp.term == n.durable.currentTerm and resp.granted) {
        val nextVotes = n.votesGranted.union(Set(resp.from))
        if (hasVoteQuorum(nextVotes, n.config)) {
          // Elected leader: Raft §8 appends current-term NoOp -> Path 2B awaiting_persist!
          val prevLast = logicalLen(n.durable)
          val dNoop: DurableState = {
            ...n.durable,
            log: n.durable.log.append({ term: n.durable.currentTerm, payload: Noop }),
          }
          val lastIdx = logicalLen(dNoop)
          val members = allConfigMembers(n.config)
          val nextM = members.mapBy(m => if (m == resp.to) lastIdx + 1 else prevLast + 1)
          val matchM = members.mapBy(m => if (m == resp.to) lastIdx else 0)
          val vInit: VolatileState = {
            role: "leader",
            commitIndex: n.commitIndex,
            config: n.config,
            lastConfigIndex: n.lastConfigIndex,
            votesGranted: nextVotes,
            nextIndex: nextM,
            matchIndex: matchM,
            catchUpRemovedPeers: Map(),
          }
          val bInit = broadcastRep(resp.to, dNoop, n.durableSnapshotHistory, n.commitIndex, n.config, nextM, Map())
          val adv = runAdvanceLeaderCommit(resp.to, dNoop, n.durableSnapshotHistory, vInit)
          val pend: PendingOp = {
            nextDurable: adv.durable,
            nextSnapshotHistory: n.durableSnapshotHistory,
            nextVolatile: adv.volatile,
            deferred: mergeBatches(bInit, adv.batch),
            evidence: EvNone,
          }
          all {
            nodes' = nodes.set(resp.to, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
            rvReqs' = rvReqs,
            rvResps' = rvResps.exclude(Set(resp)),
            aeReqs' = aeReqs,
            aeResps' = aeResps,
            snapReqs' = snapReqs,
            snapResps' = snapResps,
            keepGhost,
            keepWitnesses,
          }
        } else {
          all {
            nodes' = nodes.set(resp.to, { ...n, votesGranted: nextVotes }),
            rvReqs' = rvReqs,
            rvResps' = rvResps.exclude(Set(resp)),
            aeReqs' = aeReqs,
            aeResps' = aeResps,
            snapReqs' = snapReqs,
            snapResps' = snapResps,
            keepGhost,
            keepWitnesses,
          }
        }
      } else {
        all {
          nodes' = nodes,
          rvReqs' = rvReqs,
          rvResps' = rvResps.exclude(Set(resp)),
          aeReqs' = aeReqs,
          aeResps' = aeResps,
          snapReqs' = snapReqs,
          snapResps' = snapResps,
          keepGhost,
          keepWitnesses,
        }
      }
    }
  }

  // ── 8. Propose Client Command (Stage 1 -> Path 2B awaiting_persist) ──

  action proposeCmd(leader: str, cmd: str): bool = {
    val n = nodes.get(leader)
    val d1: DurableState = {
      ...n.durable,
      log: n.durable.log.append({ term: n.durable.currentTerm, payload: Command({ command: cmd }) }),
    }
    val propIdx = logicalLen(d1)
    val v1: VolatileState = {
      ...nodeVolatile(n),
      matchIndex: n.matchIndex.put(leader, propIdx),
    }
    val b1 = broadcastRep(leader, d1, n.durableSnapshotHistory, v1.commitIndex, v1.config, v1.nextIndex, v1.catchUpRemovedPeers)
    val adv = runAdvanceLeaderCommit(leader, d1, n.durableSnapshotHistory, v1)
    val pend: PendingOp = {
      nextDurable: adv.durable,
      nextSnapshotHistory: n.durableSnapshotHistory,
      nextVolatile: adv.volatile,
      deferred: mergeBatches(b1, adv.batch),
      evidence: EvNone,
    }
    val propRec: PendingClientProp = { index: propIdx, term: n.durable.currentTerm, command: cmd }
    all {
      leader.in(ALL_NODES),
      cmd.in(COMMANDS),
      canStartTransition(n.gatePhase),
      n.role == "leader",
      logicalLen(n.durable) + (if (n.config.inJoint) 2 else 1) <= MAX_LOG,
      nodes' = nodes.set(leader, {
        ...n,
        gatePhase: "awaiting_persist",
        hasPending: true,
        pending: pend,
        pendingProposals: n.pendingProposals.put(propIdx, propRec),
      }),
      keepNetwork,
      keepGhost,
      keepWitnesses,
    }
  }

  // ── 9. Propose Joint-Consensus Reconfiguration C_old -> C_old,new (§6) ──

  action proposeConfig(leader: str): bool = {
    val n = nodes.get(leader)
    val jointPayload: EntryPayload = Config({
      oldMembers: n.config.oldMembers,
      newMembers: C_NEW_LIST,
      inJoint: true,
    })
    val d1: DurableState = {
      ...n.durable,
      log: n.durable.log.append({ term: n.durable.currentTerm, payload: jointPayload }),
    }
    val cfg1 = effectiveConfig(d1)
    val lastCfg1 = effectiveLastConfigIndex(d1)
    val lastIdx = logicalLen(d1)
    val tracked = ensureMembersTracked(
      leader,
      allConfigMembers(cfg1),
      lastIdx,
      n.nextIndex,
      n.matchIndex.put(leader, lastIdx),
    )
    val v1: VolatileState = {
      ...nodeVolatile(n),
      config: cfg1,
      lastConfigIndex: lastCfg1,
      nextIndex: tracked.nextIndex,
      matchIndex: tracked.matchIndex,
    }
    val b1 = broadcastRep(leader, d1, n.durableSnapshotHistory, v1.commitIndex, cfg1, tracked.nextIndex, v1.catchUpRemovedPeers)
    val adv = runAdvanceLeaderCommit(leader, d1, n.durableSnapshotHistory, v1)
    val pend: PendingOp = {
      nextDurable: adv.durable,
      nextSnapshotHistory: n.durableSnapshotHistory,
      nextVolatile: adv.volatile,
      deferred: mergeBatches(b1, adv.batch),
      evidence: EvNone,
    }
    all {
      leader.in(ALL_NODES),
      canStartTransition(n.gatePhase),
      canStartConfigChange(n.role == "leader", n.config.inJoint, n.commitIndex, n.lastConfigIndex),
      listToSet(n.config.oldMembers) == C_OLD,
      logicalLen(n.durable) + 2 <= MAX_LOG,
      nodes' = nodes.set(leader, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
      keepNetwork,
      keepGhost,
      keepWitnesses,
    }
  }

  // ── 10. Leader Sends nextIndex-Driven Replication (Path 2A: AEReq or SnapReq) ──

  action sendReplication(leader: str, peer: str): bool = {
    val n = nodes.get(leader)
    val trackedPeer = isVotingMember(peer, n.config) or peer.in(n.catchUpRemovedPeers.keys())
    val batch = buildRepForPeer(leader, n.durable, n.durableSnapshotHistory, n.commitIndex, n.nextIndex, peer)
    val isNewMsg = not(batch.aeReqs.subseteq(aeReqs) and batch.snapReqs.subseteq(snapReqs))
    all {
      leader.in(ALL_NODES),
      peer.in(ALL_NODES),
      leader != peer,
      canStartTransition(n.gatePhase),
      n.role == "leader",
      trackedPeer,
      isNewMsg,
      nodes' = nodes,
      rvReqs' = rvReqs,
      rvResps' = rvResps,
      aeReqs' = aeReqs.union(batch.aeReqs),
      aeResps' = aeResps,
      snapReqs' = snapReqs.union(batch.snapReqs),
      snapResps' = snapResps,
      leadersByTerm' = leadersByTerm,
      globalCommitted' = globalCommitted,
      globalCommittedTerm' = globalCommittedTerm,
      commitConflict' = commitConflict,
      recordAuthorizedBatch("ready", n.durable, n.commitIndex, batch, EvNone),
      ackedClientWrites' = ackedClientWrites,
      faultsLeft' = faultsLeft,
      applyFaultsLeft' = applyFaultsLeft,
      keepWitnesses,
    }
  }

  // ── 11. Deliver AppendEntriesReq (Path 2A Immediate Heartbeat OR Path 2B Persist) ──

  action deliverAEReq(req: AEReq): bool = {
    val n = nodes.get(req.to)
    val ev: OrigEvidence = EvAE({ prevLogIdx: req.prevLogIdx, prevLogTerm: req.prevLogTerm, entries: req.entries })
    val stepped = req.term > n.durable.currentTerm
    val d1 = if (stepped) { ...n.durable, currentTerm: req.term, votedFor: "" } else n.durable
    val v1 = if (stepped) stepDownVolatile(n.config, n.lastConfigIndex, n.commitIndex) else nodeVolatile(n)
    all {
      req.in(aeReqs),
      canStartTransition(n.gatePhase),
      if (req.term < d1.currentTerm) {
        val resp: AEResp = {
          term: d1.currentTerm, from: req.to, to: req.from,
          success: false, matchIdx: 0, conflictTerm: 0, conflictIndex: 1,
        }
        val batch: OutboundBatch = { ...EMPTY_BATCH, aeResps: Set(resp) }
        all {
          nodes' = nodes,
          rvReqs' = rvReqs,
          rvResps' = rvResps,
          aeReqs' = aeReqs.exclude(Set(req)),
          aeResps' = aeResps.union(Set(resp)),
          snapReqs' = snapReqs,
          snapResps' = snapResps,
          leadersByTerm' = leadersByTerm,
          globalCommitted' = globalCommitted,
          globalCommittedTerm' = globalCommittedTerm,
          commitConflict' = commitConflict,
          recordAuthorizedBatch("ready", d1, v1.commitIndex, batch, ev),
          ackedClientWrites' = ackedClientWrites,
          faultsLeft' = faultsLeft,
          applyFaultsLeft' = applyFaultsLeft,
          keepWitnesses,
        }
      } else {
        val vFollow: VolatileState = { ...v1, role: "follower" }
        val outcome =
          if (req.prevLogIdx < d1.snapshotIndex) {
            val skip = d1.snapshotIndex - req.prevLogIdx
            if (skip >= req.entries.length()) {
              {
                dOut: d1,
                vOut: vFollow,
                resp: { term: d1.currentTerm, from: req.to, to: req.from, success: true, matchIdx: d1.snapshotIndex, conflictTerm: 0, conflictIndex: 1 },
              }
            } else if (req.entries[skip - 1].term != d1.snapshotTerm) {
              {
                dOut: d1,
                vOut: vFollow,
                resp: { term: d1.currentTerm, from: req.to, to: req.from, success: false, matchIdx: 0, conflictTerm: 0, conflictIndex: d1.snapshotIndex + 1 },
              }
            } else {
              val trimmed = req.entries.slice(skip, req.entries.length())
              val candLog = mergeLogPure(d1.log, 0, trimmed)
              val candD = { ...d1, log: candLog }
              if (not(appendEntriesSuffixMatchesDurable(candD, req.prevLogIdx, req.entries))) {
                {
                  dOut: d1,
                  vOut: vFollow,
                  resp: { term: d1.currentTerm, from: req.to, to: req.from, success: false, matchIdx: 0, conflictTerm: 0, conflictIndex: d1.snapshotIndex + 1 },
                }
              } else {
                val newLen = logicalLen(candD)
                val oldC = min2(vFollow.commitIndex, newLen)
                val effLC = min2(req.leaderCommit, req.prevLogIdx + req.entries.length())
                val nextC = advanceFollowerCommit(oldC, effLC, newLen)
                val v2 = { ...vFollow, commitIndex: nextC, config: effectiveConfig(candD), lastConfigIndex: effectiveLastConfigIndex(candD) }
                {
                  dOut: candD,
                  vOut: v2,
                  resp: { term: candD.currentTerm, from: req.to, to: req.from, success: true, matchIdx: candD.snapshotIndex + trimmed.length(), conflictTerm: 0, conflictIndex: 1 },
                }
              }
            }
          } else {
            val matches = snapPrevLogMatches(d1.snapshotIndex, d1.snapshotTerm, d1.log, req.prevLogIdx, req.prevLogTerm)
            if (not(matches)) {
              val hint = computeConflictHint(d1, req.prevLogIdx)
              {
                dOut: d1,
                vOut: vFollow,
                resp: { term: d1.currentTerm, from: req.to, to: req.from, success: false, matchIdx: 0, conflictTerm: hint.conflictTerm, conflictIndex: hint.conflictIndex },
              }
            } else {
              val localPrev = req.prevLogIdx - d1.snapshotIndex
              val candLog = mergeLogPure(d1.log, localPrev, req.entries)
              val candD = { ...d1, log: candLog }
              if (not(appendEntriesSuffixMatchesDurable(candD, req.prevLogIdx, req.entries))) {
                {
                  dOut: d1,
                  vOut: vFollow,
                  resp: { term: d1.currentTerm, from: req.to, to: req.from, success: false, matchIdx: 0, conflictTerm: 0, conflictIndex: max2(1, req.prevLogIdx + 1) },
                }
              } else {
                val newLen = logicalLen(candD)
                val oldC = min2(vFollow.commitIndex, newLen)
                val effLC = min2(req.leaderCommit, req.prevLogIdx + req.entries.length())
                val nextC = advanceFollowerCommit(oldC, effLC, newLen)
                val v2 = { ...vFollow, commitIndex: nextC, config: effectiveConfig(candD), lastConfigIndex: effectiveLastConfigIndex(candD) }
                {
                  dOut: candD,
                  vOut: v2,
                  resp: { term: candD.currentTerm, from: req.to, to: req.from, success: true, matchIdx: req.prevLogIdx + req.entries.length(), conflictTerm: 0, conflictIndex: 1 },
                }
              }
            }
          }
        val batch: OutboundBatch = { ...EMPTY_BATCH, aeResps: Set(outcome.resp) }
        val nextPhase = nextGatePhaseOnPropose(n.gatePhase, n.durable, outcome.dOut)
        if (nextPhase == "ready") {
          // Path 2A — Immediate Release (e.g., same-term heartbeat advancing commitIndex!)
          val newConf = hasCommitConflict(globalCommitted, outcome.dOut, n.commitIndex, outcome.vOut.commitIndex)
          val hbCommit = req.entries.length() == 0 and outcome.vOut.commitIndex > n.commitIndex
          val reconfigDone =
            not(outcome.vOut.config.inJoint) and
            listToSet(outcome.vOut.config.oldMembers) == C_NEW and
            outcome.vOut.commitIndex >= outcome.vOut.lastConfigIndex
          val recoveredPrior =
            isNoopRecoveringPriorCommit(outcome.dOut, n.commitIndex, outcome.vOut.commitIndex)
          all {
            nodes' = nodes.set(req.to, applyVolatile(n, outcome.vOut)),
            rvReqs' = rvReqs,
            rvResps' = rvResps,
            aeReqs' = aeReqs.exclude(Set(req)),
            aeResps' = aeResps.union(Set(outcome.resp)),
            snapReqs' = snapReqs,
            snapResps' = snapResps,
            leadersByTerm' = leadersByTerm,
            globalCommitted' = recordCommitted(globalCommitted, outcome.dOut, n.commitIndex, outcome.vOut.commitIndex),
            globalCommittedTerm' = recordCommittedTerms(globalCommittedTerm, outcome.dOut, n.commitIndex, outcome.vOut.commitIndex),
            commitConflict' = (commitConflict or newConf),
            recordAuthorizedBatch("ready", outcome.dOut, outcome.vOut.commitIndex, batch, ev),
            ackedClientWrites' = ackedClientWrites,
            faultsLeft' = faultsLeft,
            applyFaultsLeft' = applyFaultsLeft,
            persistFailKeepOldWitness' = persistFailKeepOldWitness,
            ambiguousPersistRecoverNewWitness' = ambiguousPersistRecoverNewWitness,
            crashBeforeConfirmWitness' = crashBeforeConfirmWitness,
            immediateHeartbeatCommitWitness' = (immediateHeartbeatCommitWitness or hbCommit),
            compactAfterApplyWitness' = compactAfterApplyWitness,
            installSnapshotOnJoinerBeforeConfigWitness' = installSnapshotOnJoinerBeforeConfigWitness,
            joinerRefusesEmptyCompactWitness' = joinerRefusesEmptyCompactWitness,
            reconfigCompleteWitness' = (reconfigCompleteWitness or reconfigDone),
            noopRecoversPriorCommitWitness' = (noopRecoversPriorCommitWitness or recoveredPrior),
            batchApplyWithNoOpWitness' = batchApplyWithNoOpWitness,
            clientAckWitness' = clientAckWitness,
          }
        } else {
          // Path 2B — Persisted Release
          val pend: PendingOp = {
            nextDurable: outcome.dOut,
            nextSnapshotHistory: n.durableSnapshotHistory,
            nextVolatile: outcome.vOut,
            deferred: batch,
            evidence: ev,
          }
          all {
            nodes' = nodes.set(req.to, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
            rvReqs' = rvReqs,
            rvResps' = rvResps,
            aeReqs' = aeReqs.exclude(Set(req)),
            aeResps' = aeResps,
            snapReqs' = snapReqs,
            snapResps' = snapResps,
            keepGhost,
            keepWitnesses,
          }
        }
      }
    }
  }

  // ── 12. Deliver AppendEntriesResp (Path 2A or Path 2B on Step-Down / C_new Append) ──

  action deliverAEResp(resp: AEResp): bool = {
    val n = nodes.get(resp.to)
    all {
      resp.in(aeResps),
      canStartTransition(n.gatePhase),
      if (resp.term > n.durable.currentTerm) {
        val dNext = { ...n.durable, currentTerm: resp.term, votedFor: "" }
        val vNext = stepDownVolatile(n.config, n.lastConfigIndex, n.commitIndex)
        val pend: PendingOp = {
          nextDurable: dNext,
          nextSnapshotHistory: n.durableSnapshotHistory,
          nextVolatile: vNext,
          deferred: EMPTY_BATCH,
          evidence: EvNone,
        }
        all {
          nodes' = nodes.set(resp.to, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
          rvReqs' = rvReqs,
          rvResps' = rvResps,
          aeReqs' = aeReqs,
          aeResps' = aeResps.exclude(Set(resp)),
          snapReqs' = snapReqs,
          snapResps' = snapResps,
          keepGhost,
          keepWitnesses,
        }
      } else if (n.role == "leader" and resp.term == n.durable.currentTerm) {
        val lastIdx = logicalLen(n.durable)
        val tracked = ensureMembersTracked(resp.to, Set(resp.from), lastIdx, n.nextIndex, n.matchIndex)
        if (resp.success) {
          val prevMatch = tracked.matchIndex.get(resp.from)
          val nextMatch = max2(prevMatch, resp.matchIdx)
          val curNext = tracked.nextIndex.get(resp.from)
          val nextNext = if (curNext < nextMatch + 1) nextMatch + 1 else curNext
          val nextCatch =
            if (resp.from.in(n.catchUpRemovedPeers.keys()) and nextMatch >= n.catchUpRemovedPeers.get(resp.from))
              n.catchUpRemovedPeers.keys().exclude(Set(resp.from)).mapBy(k => n.catchUpRemovedPeers.get(k))
            else n.catchUpRemovedPeers
          val v1: VolatileState = {
            ...nodeVolatile(n),
            nextIndex: tracked.nextIndex.put(resp.from, nextNext),
            matchIndex: tracked.matchIndex.put(resp.from, nextMatch),
            catchUpRemovedPeers: nextCatch,
          }
          val adv = runAdvanceLeaderCommit(resp.to, n.durable, n.durableSnapshotHistory, v1)
          val curNextAfter = if (resp.from.in(adv.volatile.nextIndex.keys())) adv.volatile.nextIndex.get(resp.from) else 1
          val needFollowUp =
            curNextAfter <= logicalLen(adv.durable) and
            adv.volatile.role == "leader" and
            (isVotingMember(resp.from, adv.volatile.config) or resp.from.in(adv.volatile.catchUpRemovedPeers.keys()))
          val followBatch =
            if (needFollowUp) buildRepForPeer(resp.to, adv.durable, n.durableSnapshotHistory, adv.volatile.commitIndex, adv.volatile.nextIndex, resp.from)
            else EMPTY_BATCH
          val totalBatch = mergeBatches(adv.batch, followBatch)
          val nextPhase = nextGatePhaseOnPropose(n.gatePhase, n.durable, adv.durable)
          if (nextPhase == "ready") {
            val newConf = hasCommitConflict(globalCommitted, adv.durable, n.commitIndex, adv.volatile.commitIndex)
            val reconfigDone =
              not(adv.volatile.config.inJoint) and
              listToSet(adv.volatile.config.oldMembers) == C_NEW and
              adv.volatile.commitIndex >= adv.volatile.lastConfigIndex
            val recoveredPrior =
              isNoopRecoveringPriorCommit(adv.durable, n.commitIndex, adv.volatile.commitIndex)
            all {
              nodes' = nodes.set(resp.to, applyVolatile(n, adv.volatile)),
              rvReqs' = rvReqs,
              rvResps' = rvResps,
              aeReqs' = aeReqs.union(totalBatch.aeReqs),
              aeResps' = aeResps.exclude(Set(resp)),
              snapReqs' = snapReqs.union(totalBatch.snapReqs),
              snapResps' = snapResps,
              leadersByTerm' = leadersByTerm,
              globalCommitted' = recordCommitted(globalCommitted, adv.durable, n.commitIndex, adv.volatile.commitIndex),
              globalCommittedTerm' = recordCommittedTerms(globalCommittedTerm, adv.durable, n.commitIndex, adv.volatile.commitIndex),
              commitConflict' = (commitConflict or newConf),
              recordAuthorizedBatch("ready", adv.durable, adv.volatile.commitIndex, totalBatch, EvNone),
              ackedClientWrites' = ackedClientWrites,
              faultsLeft' = faultsLeft,
              applyFaultsLeft' = applyFaultsLeft,
              persistFailKeepOldWitness' = persistFailKeepOldWitness,
              ambiguousPersistRecoverNewWitness' = ambiguousPersistRecoverNewWitness,
              crashBeforeConfirmWitness' = crashBeforeConfirmWitness,
              immediateHeartbeatCommitWitness' = immediateHeartbeatCommitWitness,
              compactAfterApplyWitness' = compactAfterApplyWitness,
              installSnapshotOnJoinerBeforeConfigWitness' = installSnapshotOnJoinerBeforeConfigWitness,
              joinerRefusesEmptyCompactWitness' = joinerRefusesEmptyCompactWitness,
              reconfigCompleteWitness' = (reconfigCompleteWitness or reconfigDone),
              noopRecoversPriorCommitWitness' = (noopRecoversPriorCommitWitness or recoveredPrior),
              batchApplyWithNoOpWitness' = batchApplyWithNoOpWitness,
              clientAckWitness' = clientAckWitness,
            }
          } else {
            val pend: PendingOp = {
              nextDurable: adv.durable,
              nextSnapshotHistory: n.durableSnapshotHistory,
              nextVolatile: adv.volatile,
              deferred: totalBatch,
              evidence: EvNone,
            }
            all {
              nodes' = nodes.set(resp.to, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
              rvReqs' = rvReqs,
              rvResps' = rvResps,
              aeReqs' = aeReqs,
              aeResps' = aeResps.exclude(Set(resp)),
              snapReqs' = snapReqs,
              snapResps' = snapResps,
              keepGhost,
              keepWitnesses,
            }
          }
        } else {
          // Rejected AppendEntriesResp: backtrack nextIndex safely (>= matchIndex + 1)
          val curNext = tracked.nextIndex.get(resp.from)
          val minNext = tracked.matchIndex.get(resp.from) + 1
          val backed = max2(minNext, nextIndexOnReject(curNext, resp.conflictTerm, max2(1, resp.conflictIndex)))
          val nextM2 = if (backed < curNext) tracked.nextIndex.put(resp.from, backed) else tracked.nextIndex
          val retryBatch =
            if (backed < curNext) buildRepForPeer(resp.to, n.durable, n.durableSnapshotHistory, n.commitIndex, nextM2, resp.from)
            else EMPTY_BATCH
          all {
            nodes' = nodes.set(resp.to, { ...n, nextIndex: nextM2, matchIndex: tracked.matchIndex }),
            rvReqs' = rvReqs,
            rvResps' = rvResps,
            aeReqs' = aeReqs.union(retryBatch.aeReqs),
            aeResps' = aeResps.exclude(Set(resp)),
            snapReqs' = snapReqs.union(retryBatch.snapReqs),
            snapResps' = snapResps,
            leadersByTerm' = leadersByTerm,
            globalCommitted' = globalCommitted,
            globalCommittedTerm' = globalCommittedTerm,
            commitConflict' = commitConflict,
            recordAuthorizedBatch("ready", n.durable, n.commitIndex, retryBatch, EvNone),
            ackedClientWrites' = ackedClientWrites,
            faultsLeft' = faultsLeft,
            applyFaultsLeft' = applyFaultsLeft,
            keepWitnesses,
          }
        }
      } else {
        all {
          nodes' = nodes,
          rvReqs' = rvReqs,
          rvResps' = rvResps,
          aeReqs' = aeReqs,
          aeResps' = aeResps.exclude(Set(resp)),
          snapReqs' = snapReqs,
          snapResps' = snapResps,
          keepGhost,
          keepWitnesses,
        }
      }
    }
  }

  // ── 13. Deliver InstallSnapshotReq (Path 2A Covered Branch OR Path 2B Install) ──

  action deliverSnapReq(req: SnapReq): bool = {
    val n = nodes.get(req.to)
    val ev: OrigEvidence = EvSnap({ lastIncludedIndex: req.lastIncludedIndex, config: req.config })
    val stepped = req.term > n.durable.currentTerm
    val d1 = if (stepped) { ...n.durable, currentTerm: req.term, votedFor: "" } else n.durable
    val v1 = if (stepped) stepDownVolatile(n.config, n.lastConfigIndex, n.commitIndex) else nodeVolatile(n)
    all {
      req.in(snapReqs),
      canStartTransition(n.gatePhase),
      if (req.term < d1.currentTerm) {
        val resp: SnapResp = { term: d1.currentTerm, from: req.to, to: req.from, success: false, matchIdx: 0 }
        val batch: OutboundBatch = { ...EMPTY_BATCH, snapResps: Set(resp) }
        all {
          nodes' = nodes,
          rvReqs' = rvReqs,
          rvResps' = rvResps,
          aeReqs' = aeReqs,
          aeResps' = aeResps,
          snapReqs' = snapReqs.exclude(Set(req)),
          snapResps' = snapResps.union(Set(resp)),
          leadersByTerm' = leadersByTerm,
          globalCommitted' = globalCommitted,
          globalCommittedTerm' = globalCommittedTerm,
          commitConflict' = commitConflict,
          recordAuthorizedBatch("ready", d1, v1.commitIndex, batch, ev),
          ackedClientWrites' = ackedClientWrites,
          faultsLeft' = faultsLeft,
          applyFaultsLeft' = applyFaultsLeft,
          keepWitnesses,
        }
      } else {
        val vFollow: VolatileState = { ...v1, role: "follower" }
        val accept = canAcceptSnapshot(d1.currentTerm, req.term, d1.snapshotIndex, vFollow.commitIndex, req.lastIncludedIndex, req.config)
        val outcome =
          if (not(accept)) {
            {
              dOut: d1,
              histOut: n.durableSnapshotHistory,
              vOut: vFollow,
              resp: { term: d1.currentTerm, from: req.to, to: req.from, success: true, matchIdx: max2(d1.snapshotIndex, vFollow.commitIndex) },
            }
          } else {
            val nextLog = installSnapSuffixPure(d1.snapshotIndex, d1.log, req.lastIncludedIndex, req.lastIncludedTerm)
            val d2: DurableState = {
              ...d1,
              snapshotIndex: req.lastIncludedIndex,
              snapshotTerm: req.lastIncludedTerm,
              snapshotData: "snap",
              snapshotConfig: req.config,
              log: nextLog,
            }
            val v2: VolatileState = {
              ...vFollow,
              commitIndex: max2(vFollow.commitIndex, req.lastIncludedIndex),
              config: effectiveConfig(d2),
              lastConfigIndex: effectiveLastConfigIndex(d2),
            }
            {
              dOut: d2,
              histOut: req.snapHistory,
              vOut: v2,
              resp: { term: d2.currentTerm, from: req.to, to: req.from, success: true, matchIdx: req.lastIncludedIndex },
            }
          }
        val batch: OutboundBatch = { ...EMPTY_BATCH, snapResps: Set(outcome.resp) }
        val nextPhase = nextGatePhaseOnPropose(n.gatePhase, n.durable, outcome.dOut)
        if (nextPhase == "ready") {
          all {
            nodes' = nodes.set(req.to, applyVolatile(n, outcome.vOut)),
            rvReqs' = rvReqs,
            rvResps' = rvResps,
            aeReqs' = aeReqs,
            aeResps' = aeResps,
            snapReqs' = snapReqs.exclude(Set(req)),
            snapResps' = snapResps.union(Set(outcome.resp)),
            leadersByTerm' = leadersByTerm,
            globalCommitted' = globalCommitted,
            globalCommittedTerm' = globalCommittedTerm,
            commitConflict' = commitConflict,
            recordAuthorizedBatch("ready", outcome.dOut, outcome.vOut.commitIndex, batch, ev),
            ackedClientWrites' = ackedClientWrites,
            faultsLeft' = faultsLeft,
            applyFaultsLeft' = applyFaultsLeft,
            keepWitnesses,
          }
        } else {
          val pend: PendingOp = {
            nextDurable: outcome.dOut,
            nextSnapshotHistory: outcome.histOut,
            nextVolatile: outcome.vOut,
            deferred: batch,
            evidence: ev,
          }
          all {
            nodes' = nodes.set(req.to, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
            rvReqs' = rvReqs,
            rvResps' = rvResps,
            aeReqs' = aeReqs,
            aeResps' = aeResps,
            snapReqs' = snapReqs.exclude(Set(req)),
            snapResps' = snapResps,
            keepGhost,
            keepWitnesses,
          }
        }
      }
    }
  }

  // ── 14. Deliver InstallSnapshotResp ──

  action deliverSnapResp(resp: SnapResp): bool = {
    val n = nodes.get(resp.to)
    all {
      resp.in(snapResps),
      canStartTransition(n.gatePhase),
      if (resp.term > n.durable.currentTerm) {
        val dNext = { ...n.durable, currentTerm: resp.term, votedFor: "" }
        val vNext = stepDownVolatile(n.config, n.lastConfigIndex, n.commitIndex)
        val pend: PendingOp = {
          nextDurable: dNext,
          nextSnapshotHistory: n.durableSnapshotHistory,
          nextVolatile: vNext,
          deferred: EMPTY_BATCH,
          evidence: EvNone,
        }
        all {
          nodes' = nodes.set(resp.to, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
          rvReqs' = rvReqs,
          rvResps' = rvResps,
          aeReqs' = aeReqs,
          aeResps' = aeResps,
          snapReqs' = snapReqs,
          snapResps' = snapResps.exclude(Set(resp)),
          keepGhost,
          keepWitnesses,
        }
      } else if (n.role == "leader" and resp.term == n.durable.currentTerm and resp.success) {
        val lastIdx = logicalLen(n.durable)
        val tracked = ensureMembersTracked(resp.to, Set(resp.from), lastIdx, n.nextIndex, n.matchIndex)
        val prevMatch = tracked.matchIndex.get(resp.from)
        val nextMatch = max2(prevMatch, resp.matchIdx)
        val curNext = tracked.nextIndex.get(resp.from)
        val nextNext = if (curNext < nextMatch + 1) nextMatch + 1 else curNext
        val nextCatch =
          if (resp.from.in(n.catchUpRemovedPeers.keys()) and nextMatch >= n.catchUpRemovedPeers.get(resp.from))
            n.catchUpRemovedPeers.keys().exclude(Set(resp.from)).mapBy(k => n.catchUpRemovedPeers.get(k))
          else n.catchUpRemovedPeers
        val v1: VolatileState = {
          ...nodeVolatile(n),
          nextIndex: tracked.nextIndex.put(resp.from, nextNext),
          matchIndex: tracked.matchIndex.put(resp.from, nextMatch),
          catchUpRemovedPeers: nextCatch,
        }
        val adv = runAdvanceLeaderCommit(resp.to, n.durable, n.durableSnapshotHistory, v1)
        val curNextAfter = if (resp.from.in(adv.volatile.nextIndex.keys())) adv.volatile.nextIndex.get(resp.from) else 1
        val needFollowUp =
          curNextAfter <= logicalLen(adv.durable) and
          adv.volatile.role == "leader" and
          (isVotingMember(resp.from, adv.volatile.config) or resp.from.in(adv.volatile.catchUpRemovedPeers.keys()))
        val followBatch =
          if (needFollowUp) buildRepForPeer(resp.to, adv.durable, n.durableSnapshotHistory, adv.volatile.commitIndex, adv.volatile.nextIndex, resp.from)
          else EMPTY_BATCH
        val totalBatch = mergeBatches(adv.batch, followBatch)
        val nextPhase = nextGatePhaseOnPropose(n.gatePhase, n.durable, adv.durable)
        if (nextPhase == "ready") {
          val newConf = hasCommitConflict(globalCommitted, adv.durable, n.commitIndex, adv.volatile.commitIndex)
          val reconfigDone =
            not(adv.volatile.config.inJoint) and
            listToSet(adv.volatile.config.oldMembers) == C_NEW and
            adv.volatile.commitIndex >= adv.volatile.lastConfigIndex
          val recoveredPrior =
            isNoopRecoveringPriorCommit(adv.durable, n.commitIndex, adv.volatile.commitIndex)
          all {
            nodes' = nodes.set(resp.to, applyVolatile(n, adv.volatile)),
            rvReqs' = rvReqs,
            rvResps' = rvResps,
            aeReqs' = aeReqs.union(totalBatch.aeReqs),
            aeResps' = aeResps,
            snapReqs' = snapReqs.union(totalBatch.snapReqs),
            snapResps' = snapResps.exclude(Set(resp)),
            leadersByTerm' = leadersByTerm,
            globalCommitted' = recordCommitted(globalCommitted, adv.durable, n.commitIndex, adv.volatile.commitIndex),
            globalCommittedTerm' = recordCommittedTerms(globalCommittedTerm, adv.durable, n.commitIndex, adv.volatile.commitIndex),
            commitConflict' = (commitConflict or newConf),
            recordAuthorizedBatch("ready", adv.durable, adv.volatile.commitIndex, totalBatch, EvNone),
            ackedClientWrites' = ackedClientWrites,
            faultsLeft' = faultsLeft,
            applyFaultsLeft' = applyFaultsLeft,
            persistFailKeepOldWitness' = persistFailKeepOldWitness,
            ambiguousPersistRecoverNewWitness' = ambiguousPersistRecoverNewWitness,
            crashBeforeConfirmWitness' = crashBeforeConfirmWitness,
            immediateHeartbeatCommitWitness' = immediateHeartbeatCommitWitness,
            compactAfterApplyWitness' = compactAfterApplyWitness,
            installSnapshotOnJoinerBeforeConfigWitness' = installSnapshotOnJoinerBeforeConfigWitness,
            joinerRefusesEmptyCompactWitness' = joinerRefusesEmptyCompactWitness,
            reconfigCompleteWitness' = (reconfigCompleteWitness or reconfigDone),
            noopRecoversPriorCommitWitness' = (noopRecoversPriorCommitWitness or recoveredPrior),
            batchApplyWithNoOpWitness' = batchApplyWithNoOpWitness,
            clientAckWitness' = clientAckWitness,
          }
        } else {
          val pend: PendingOp = {
            nextDurable: adv.durable,
            nextSnapshotHistory: n.durableSnapshotHistory,
            nextVolatile: adv.volatile,
            deferred: totalBatch,
            evidence: EvNone,
          }
          all {
            nodes' = nodes.set(resp.to, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
            rvReqs' = rvReqs,
            rvResps' = rvResps,
            aeReqs' = aeReqs,
            aeResps' = aeResps,
            snapReqs' = snapReqs,
            snapResps' = snapResps.exclude(Set(resp)),
            keepGhost,
            keepWitnesses,
          }
        }
      } else {
        all {
          nodes' = nodes,
          rvReqs' = rvReqs,
          rvResps' = rvResps,
          aeReqs' = aeReqs,
          aeResps' = aeResps,
          snapReqs' = snapReqs,
          snapResps' = snapResps.exclude(Set(resp)),
          keepGhost,
          keepWitnesses,
        }
      }
    }
  }

  // ── 15. Stage 3A Restore Snapshot (`restore_pending` -> `synced`) ──

  action restoreSnapshot(id: str): bool = {
    val n = nodes.get(id)
    val snapIdx = n.durable.snapshotIndex
    val keptProps = n.pendingProposals.keys().filter(k => k > snapIdx).mapBy(k => n.pendingProposals.get(k))
    all {
      id.in(ALL_NODES),
      canRestoreSnapshot(n.gatePhase, n.applyStatus, snapIdx, n.lastApplied, snapIdx),
      nodes' = nodes.set(id, {
        ...n,
        lastApplied: snapIdx,
        applyStatus: deriveApplyStatus(snapIdx, snapIdx),
        appliedHistory: n.durableSnapshotHistory,
        pendingProposals: keptProps,
        batchNoopCommitTarget: if (snapIdx >= n.batchNoopCommitTarget) 0 else n.batchNoopCommitTarget,
      }),
      keepNetwork,
      keepGhost,
      keepWitnesses,
    }
  }

  // ── 16. Stage 3B Apply Next Entry (`nextEntryToApply` + `confirmApplied` + Client Ack) ──

  action applyNext(id: str): bool = {
    val n = nodes.get(id)
    val nextIdx = n.lastApplied + 1
    all {
      id.in(ALL_NODES),
      canApplyNextEntry(n.gatePhase, n.applyStatus, n.durable.snapshotIndex, n.commitIndex, n.lastApplied, nextIdx),
      val entry = n.durable.log[nextIdx - n.durable.snapshotIndex - 1]
      val isCmd = EntryPayload_is_command(entry.payload)
      val isNoop = EntryPayload_is_noop(entry.payload)
      val nextHist =
        if (isCmd) n.appliedHistory.append({ index: nextIdx, command: EntryPayload_command(entry.payload) })
        else n.appliedHistory
      val hasProp = nextIdx.in(n.pendingProposals.keys())
      val prop = if (hasProp) n.pendingProposals.get(nextIdx) else { index: 0, term: 0, command: "" }
      val canAck =
        hasProp and canCompleteClientProposal(
          n.gatePhase,
          n.applyStatus,
          n.durable.snapshotIndex,
          n.commitIndex,
          n.lastApplied,
          prop.index,
          prop.term,
          prop.command,
          entry,
        )
      val nextAcks =
        if (canAck) ackedClientWrites.union(Set({
          index: prop.index,
          term: prop.term,
          command: prop.command,
        }))
        else ackedClientWrites
      val nextProps =
        if (hasProp) n.pendingProposals.keys().exclude(Set(nextIdx)).mapBy(k => n.pendingProposals.get(k))
        else n.pendingProposals
      val hasCommittedCmdAhead =
        (nextIdx + 1).to(n.commitIndex).exists(k =>
          k > n.durable.snapshotIndex and
          k <= logicalLen(n.durable) and
          EntryPayload_is_command(n.durable.log[k - n.durable.snapshotIndex - 1].payload)
        )
      val nextBatchTarget =
        if (isNoop and hasCommittedCmdAhead) max2(n.batchNoopCommitTarget, n.commitIndex)
        else if (nextIdx >= n.batchNoopCommitTarget) 0
        else n.batchNoopCommitTarget
      val batchHit = isCmd and nextIdx <= n.batchNoopCommitTarget
      val joinerEmptyRefused =
        id == "s4" and
        nextIdx > n.durable.snapshotIndex and
        not(canCompactUnderGate("ready", "synced", n.durable, n.commitIndex, nextIdx, nextIdx, nextIdx))
      all {
        nodes' = nodes.set(id, {
          ...n,
          lastApplied: nextIdx,
          appliedHistory: nextHist,
          pendingProposals: nextProps,
          batchNoopCommitTarget: nextBatchTarget,
        }),
        keepNetwork,
        leadersByTerm' = leadersByTerm,
        globalCommitted' = globalCommitted,
        globalCommittedTerm' = globalCommittedTerm,
        commitConflict' = commitConflict,
        authOk' = authOk,
        keepAuthorized,
        ackedClientWrites' = nextAcks,
        faultsLeft' = faultsLeft,
        applyFaultsLeft' = applyFaultsLeft,
        persistFailKeepOldWitness' = persistFailKeepOldWitness,
        ambiguousPersistRecoverNewWitness' = ambiguousPersistRecoverNewWitness,
        crashBeforeConfirmWitness' = crashBeforeConfirmWitness,
        immediateHeartbeatCommitWitness' = immediateHeartbeatCommitWitness,
        compactAfterApplyWitness' = compactAfterApplyWitness,
        installSnapshotOnJoinerBeforeConfigWitness' = installSnapshotOnJoinerBeforeConfigWitness,
        joinerRefusesEmptyCompactWitness' = (joinerRefusesEmptyCompactWitness or joinerEmptyRefused),
        reconfigCompleteWitness' = reconfigCompleteWitness,
        noopRecoversPriorCommitWitness' = noopRecoversPriorCommitWitness,
        batchApplyWithNoOpWitness' = (batchApplyWithNoOpWitness or batchHit),
        clientAckWitness' = (clientAckWitness or canAck),
      },
    }
  }

  // ── 17. Stage 3 Fail-Closed Application Error (`failApply()`) ──

  action failApply(id: str): bool = {
    val n = nodes.get(id)
    val hasStage3Work =
      n.applyStatus == "restore_pending" or n.lastApplied < n.commitIndex
    all {
      id.in(ALL_NODES),
      applyFaultsLeft > 0,
      n.gatePhase == "ready",
      hasStage3Work,
      nodes' = nodes.set(id, {
        ...n,
        gatePhase: "halted",
        hasPending: false,
        pending: dummyPending(n.durable),
        pendingProposals: Map(),
      }),
      keepNetwork,
      leadersByTerm' = leadersByTerm,
      globalCommitted' = globalCommitted,
      globalCommittedTerm' = globalCommittedTerm,
      commitConflict' = commitConflict,
      authOk' = authOk,
      keepAuthorized,
      ackedClientWrites' = ackedClientWrites,
      faultsLeft' = faultsLeft,
      applyFaultsLeft' = applyFaultsLeft - 1,
      keepWitnesses,
    }
  }

  // ── 18. Stage 1 Log Compaction at `lastApplied` (Path 2B awaiting_persist) ──

  action compact(id: str): bool = {
    val n = nodes.get(id)
    val compactTo = n.lastApplied
    all {
      id.in(ALL_NODES),
      canCompactUnderGate(n.gatePhase, n.applyStatus, n.durable, n.commitIndex, n.lastApplied, compactTo, compactTo),
      val newSnapTerm = snapTermAt(n.durable.snapshotIndex, n.durable.snapshotTerm, n.durable.log, compactTo)
      val count = compactTo - n.durable.snapshotIndex
      val cfgOff = lastConfigOffsetInPrefix(n.durable.log, count)
      val newSnapCfg = if (cfgOff >= 0) cfgFromPayload(n.durable.log[cfgOff].payload) else n.durable.snapshotConfig
      val newSuffix = n.durable.log.slice(count, n.durable.log.length())
      val dNext: DurableState = {
        ...n.durable,
        snapshotIndex: compactTo,
        snapshotTerm: newSnapTerm,
        snapshotData: "snap",
        snapshotConfig: newSnapCfg,
        log: newSuffix,
      }
      val vNext: VolatileState = {
        ...nodeVolatile(n),
        config: effectiveConfig(dNext),
        lastConfigIndex: effectiveLastConfigIndex(dNext),
      }
      val pend: PendingOp = {
        nextDurable: dNext,
        nextSnapshotHistory: n.appliedHistory,
        nextVolatile: vNext,
        deferred: EMPTY_BATCH,
        evidence: EvNone,
      }
      all {
        nodes' = nodes.set(id, { ...n, gatePhase: "awaiting_persist", hasPending: true, pending: pend }),
        keepNetwork,
        keepGhost,
        persistFailKeepOldWitness' = persistFailKeepOldWitness,
        ambiguousPersistRecoverNewWitness' = ambiguousPersistRecoverNewWitness,
        crashBeforeConfirmWitness' = crashBeforeConfirmWitness,
        immediateHeartbeatCommitWitness' = immediateHeartbeatCommitWitness,
        compactAfterApplyWitness' = true,
        installSnapshotOnJoinerBeforeConfigWitness' = installSnapshotOnJoinerBeforeConfigWitness,
        joinerRefusesEmptyCompactWitness' = joinerRefusesEmptyCompactWitness,
        reconfigCompleteWitness' = reconfigCompleteWitness,
        noopRecoversPriorCommitWitness' = noopRecoversPriorCommitWitness,
        batchApplyWithNoOpWitness' = batchApplyWithNoOpWitness,
        clientAckWitness' = clientAckWitness,
      },
    }
  }

  // ── Next-State Relation ──────────────────────────────────────

  action step = {
    val awaiting = ALL_NODES.filter(id => nodes.get(id).gatePhase == "awaiting_persist")
    val timeoutReady = ALL_NODES.filter(id => {
      val n = nodes.get(id)
      n.role != "leader" and
      canStartTransition(n.gatePhase) and
      isVotingMember(id, n.config) and
      n.durable.currentTerm < MAX_TERM and
      logicalLen(n.durable) + (if (n.config.inJoint) 2 else 1) <= MAX_LOG
    })
    val cmdLeaders = ALL_NODES.filter(id => {
      val n = nodes.get(id)
      canStartTransition(n.gatePhase) and
      n.role == "leader" and
      logicalLen(n.durable) + (if (n.config.inJoint) 2 else 1) <= MAX_LOG
    })
    val cfgLeaders = ALL_NODES.filter(id => {
      val n = nodes.get(id)
      canStartTransition(n.gatePhase) and
      canStartConfigChange(n.role == "leader", n.config.inJoint, n.commitIndex, n.lastConfigIndex) and
      listToSet(n.config.oldMembers) == C_OLD and
      logicalLen(n.durable) + 2 <= MAX_LOG
    })
    val repLeaders = ALL_NODES.filter(id => {
      val n = nodes.get(id)
      canStartTransition(n.gatePhase) and n.role == "leader"
    })
    val crashReady = ALL_NODES.filter(id => {
      val n = nodes.get(id)
      n.gatePhase == "halted" or
      (n.gatePhase == "ready" and faultsLeft > 0 and (n.role != "follower" or logicalLen(n.disk) > 0))
    })
    val restoreReady = ALL_NODES.filter(id => {
      val n = nodes.get(id)
      canRestoreSnapshot(n.gatePhase, n.applyStatus, n.durable.snapshotIndex, n.lastApplied, n.durable.snapshotIndex)
    })
    val applyReady = ALL_NODES.filter(id => {
      val n = nodes.get(id)
      canApplyNextEntry(n.gatePhase, n.applyStatus, n.durable.snapshotIndex, n.commitIndex, n.lastApplied, n.lastApplied + 1)
    })
    val failApplyReady = ALL_NODES.filter(id => {
      val n = nodes.get(id)
      applyFaultsLeft > 0 and n.gatePhase == "ready" and
      (n.applyStatus == "restore_pending" or n.lastApplied < n.commitIndex)
    })
    val compactReady = ALL_NODES.filter(id => {
      val n = nodes.get(id)
      canCompactUnderGate(n.gatePhase, n.applyStatus, n.durable, n.commitIndex, n.lastApplied, n.lastApplied, n.lastApplied)
    })
    any {
      all {
        timeoutReady.size() > 0,
        nondet id = timeoutReady.oneOf()
        timeout(id),
      },
      all {
        awaiting.size() > 0,
        nondet id = awaiting.oneOf()
        persistOk(id),
      },
      all {
        faultsLeft > 0,
        awaiting.size() > 0,
        nondet id = awaiting.oneOf()
        nondet diskWroteNew = Set(true, false).oneOf()
        persistFail(id, diskWroteNew),
      },
      all {
        faultsLeft > 0,
        awaiting.size() > 0,
        nondet id = awaiting.oneOf()
        nondet diskWroteNew = Set(true, false).oneOf()
        crashBeforeConfirm(id, diskWroteNew),
      },
      all {
        crashReady.size() > 0,
        nondet id = crashReady.oneOf()
        crashAndRecover(id),
      },
      all {
        rvReqs.size() > 0,
        nondet req = rvReqs.oneOf()
        deliverRVReq(req),
      },
      all {
        rvResps.size() > 0,
        nondet resp = rvResps.oneOf()
        deliverRVResp(resp),
      },
      all {
        cmdLeaders.size() > 0,
        nondet leader = cmdLeaders.oneOf()
        nondet cmd = COMMANDS.oneOf()
        proposeCmd(leader, cmd),
      },
      all {
        cfgLeaders.size() > 0,
        nondet leader = cfgLeaders.oneOf()
        proposeConfig(leader),
      },
      all {
        repLeaders.size() > 0,
        nondet leader = repLeaders.oneOf()
        val n = nodes.get(leader)
        val peers = allConfigMembers(n.config).union(n.catchUpRemovedPeers.keys()).exclude(Set(leader))
        all {
          peers.size() > 0,
          nondet peer = peers.oneOf()
          sendReplication(leader, peer),
        }
      },
      all {
        aeReqs.size() > 0,
        nondet req = aeReqs.oneOf()
        deliverAEReq(req),
      },
      all {
        aeResps.size() > 0,
        nondet resp = aeResps.oneOf()
        deliverAEResp(resp),
      },
      all {
        snapReqs.size() > 0,
        nondet req = snapReqs.oneOf()
        deliverSnapReq(req),
      },
      all {
        snapResps.size() > 0,
        nondet resp = snapResps.oneOf()
        deliverSnapResp(resp),
      },
      all {
        restoreReady.size() > 0,
        nondet id = restoreReady.oneOf()
        restoreSnapshot(id),
      },
      all {
        applyReady.size() > 0,
        nondet id = applyReady.oneOf()
        applyNext(id),
      },
      all {
        failApplyReady.size() > 0,
        nondet id = failApplyReady.oneOf()
        failApply(id),
      },
      all {
        compactReady.size() > 0,
        nondet id = compactReady.oneOf()
        compact(id),
      },
    }
  }

  // ── Four Global Safety Invariants (DESIGN_VERIFICATION.md §5.2) ──

  val ElectionSafetyInv: bool =
    leadersByTerm.keys().forall(t => leadersByTerm.get(t).size() <= 1)

  val LogMatchingInv: bool =
    ALL_NODES.forall(id => {
      val n = nodes.get(id)
      logicalLen(n.durable) <= MAX_LOG and
      logicalLen(n.disk) <= MAX_LOG and
      (n.durable.snapshotIndex == 0 implies n.durable.snapshotTerm == 0) and
      (n.disk.snapshotIndex == 0 implies n.disk.snapshotTerm == 0) and
      (n.durable.snapshotIndex > 0 implies (
        n.durable.snapshotIndex.in(globalCommitted.keys()) and
        n.durable.snapshotTerm == globalCommitted.get(n.durable.snapshotIndex).term
      )) and
      (n.disk.snapshotIndex > 0 implies (
        n.disk.snapshotIndex.in(globalCommitted.keys()) and
        n.disk.snapshotTerm == globalCommitted.get(n.disk.snapshotIndex).term
      ))
    }) and
    ALL_NODES.forall(a => ALL_NODES.forall(b => {
      val da = nodes.get(a).durable
      val db = nodes.get(b).durable
      val hi = min2(logicalLen(da), logicalLen(db))
      (a != b) implies 1.to(hi).forall(idx => {
        val ta = logicalTermAt(da, globalCommitted, idx)
        val tb = logicalTermAt(db, globalCommitted, idx)
        (ta == tb and ta > 0) implies
          1.to(idx).forall(k => logicalEntriesAgreeAt(da, db, globalCommitted, k))
      })
    }))

  val LeaderCompletenessInv: bool =
    ALL_NODES.forall(id => {
      val n = nodes.get(id)
      (n.role == "leader" and n.gatePhase != "halted") implies
        globalCommitted.keys().forall(idx =>
          (n.durable.currentTerm >= globalCommittedTerm.get(idx)) implies (
            idx <= logicalLen(n.durable) and
            (idx > n.durable.snapshotIndex implies
              logEntryEquals(n.durable.log[idx - n.durable.snapshotIndex - 1], globalCommitted.get(idx)))
          )
        )
    })

  val StateMachineSafetyInv: bool =
    not(commitConflict) and
    ALL_NODES.forall(a => ALL_NODES.forall(b => {
      val na = nodes.get(a)
      val nb = nodes.get(b)
      (na.gatePhase != "halted" and nb.gatePhase != "halted" and
       na.applyStatus == "synced" and nb.applyStatus == "synced") implies {
        val common = min2(na.appliedHistory.length(), nb.appliedHistory.length())
        0.to(common - 1).forall(i => na.appliedHistory[i] == nb.appliedHistory[i])
      }
    }))

  val CoreRaftSafetyInv: bool =
    ElectionSafetyInv and LogMatchingInv and LeaderCompletenessInv and StateMachineSafetyInv

  val EffectAuthorizationInv: bool =
    authOk and
    // Every actual network message must appear in the durably-authorized emission ledger
    rvReqs.subseteq(authorizedRVReqs) and
    rvResps.subseteq(authorizedRVResps) and
    aeReqs.subseteq(authorizedAEReqs) and
    aeResps.subseteq(authorizedAEResps) and
    snapReqs.subseteq(authorizedSnapReqs) and
    snapResps.subseteq(authorizedSnapResps) and
    // Direct state-level durability checks over actual in-flight network messages
    rvReqs.forall(m =>
      m.term <= nodes.get(m.from).durable.currentTerm and
      m.term <= nodes.get(m.from).disk.currentTerm
    ) and
    rvResps.forall(m => {
      val s = nodes.get(m.from)
      m.term <= s.durable.currentTerm and
      m.term <= s.disk.currentTerm and
      ((m.granted and m.term == s.durable.currentTerm) implies s.durable.votedFor == m.to)
    }) and
    aeReqs.forall(m =>
      m.term <= nodes.get(m.from).durable.currentTerm and
      m.term <= nodes.get(m.from).disk.currentTerm
    ) and
    aeResps.forall(m => {
      val s = nodes.get(m.from)
      m.term <= s.durable.currentTerm and
      m.term <= s.disk.currentTerm and
      ((m.success and m.term == s.durable.currentTerm) implies m.matchIdx <= logicalLen(s.durable))
    }) and
    snapReqs.forall(m => {
      val s = nodes.get(m.from)
      m.term <= s.durable.currentTerm and
      m.term <= s.disk.currentTerm and
      isValidVotingConfig(m.config) and
      m.lastIncludedIndex > 0 and
      m.lastIncludedIndex.in(globalCommitted.keys()) and
      m.lastIncludedTerm == globalCommitted.get(m.lastIncludedIndex).term
    }) and
    snapResps.forall(m => {
      val s = nodes.get(m.from)
      m.term <= s.durable.currentTerm and
      m.term <= s.disk.currentTerm and
      ((m.success and m.term == s.durable.currentTerm) implies m.matchIdx <= logicalLen(s.durable))
    }) and
    ALL_NODES.forall(id => {
      val n = nodes.get(id)
      ((n.gatePhase == "awaiting_persist") == n.hasPending) and
      (n.hasPending implies not(durableEquals(n.durable, n.pending.nextDurable))) and
      (n.gatePhase == "halted" implies not(n.hasPending)) and
      (n.gatePhase != "halted" implies (
        durableEquals(n.durable, n.disk) and
        n.durableSnapshotHistory == n.diskSnapshotHistory
      ))
    })

  val RecoveryEquivalenceInv: bool =
    ALL_NODES.forall(id => {
      val n = nodes.get(id)
      val bootCfg = localBootstrapCfg(id)
      (0 <= n.lastApplied and n.lastApplied <= n.commitIndex and n.commitIndex <= logicalLen(n.durable)) and
      (n.durable.snapshotIndex <= n.commitIndex) and
      (n.applyStatus == deriveApplyStatus(n.durable.snapshotIndex, n.lastApplied)) and
      // Bootstrap config pinning on uncompacted durable & disk state
      (n.durable.snapshotIndex == 0 implies clusterConfigEquals(n.durable.snapshotConfig, bootCfg)) and
      (n.disk.snapshotIndex == 0 implies clusterConfigEquals(n.disk.snapshotConfig, bootCfg)) and
      // Valid voting config & fold equivalence on compacted durable & disk state
      (n.durable.snapshotIndex > 0 implies (
        isValidVotingConfig(n.durable.snapshotConfig) and
        clusterConfigEquals(n.durable.snapshotConfig, foldConfigFromGlobal(GENESIS_CFG, globalCommitted, n.durable.snapshotIndex)) and
        n.durableSnapshotHistory == extractHistoryFromGlobal(globalCommitted, n.durable.snapshotIndex)
      )) and
      (n.disk.snapshotIndex > 0 implies (
        isValidVotingConfig(n.disk.snapshotConfig) and
        clusterConfigEquals(n.disk.snapshotConfig, foldConfigFromGlobal(GENESIS_CFG, globalCommitted, n.disk.snapshotIndex)) and
        n.diskSnapshotHistory == extractHistoryFromGlobal(globalCommitted, n.disk.snapshotIndex)
      )) and
      // Active config always agrees with effectiveConfig(durable)
      clusterConfigEquals(n.config, effectiveConfig(n.durable)) and
      (n.lastConfigIndex == effectiveLastConfigIndex(n.durable)) and
      // Synced non-halted application state matches exact index-preserving committed history
      ((n.gatePhase != "halted" and n.applyStatus == "synced") implies
        n.appliedHistory == extractHistoryFromGlobal(globalCommitted, n.lastApplied))
    })

  val ClientAckDurabilityInv: bool =
    ackedClientWrites.forall(ack =>
      ack.index.in(globalCommitted.keys()) and
      logEntryEquals(globalCommitted.get(ack.index), { term: ack.term, payload: Command({ command: ack.command }) }) and
      ALL_NODES.forall(id => {
        val m = nodes.get(id)
        (m.gatePhase != "halted" and m.applyStatus == "synced" and m.lastApplied >= ack.index) implies
          m.appliedHistory.indices().exists(i =>
            m.appliedHistory[i].index == ack.index and m.appliedHistory[i].command == ack.command
          )
      })
    )

  val IntegratedSafety: bool =
    CoreRaftSafetyInv and EffectAuthorizationInv and RecoveryEquivalenceInv and ClientAckDurabilityInv

  // ── 11 Enforced Non-Vacuity Observations (DESIGN_VERIFICATION.md §5.2) ──

  observation persistFailKeepOldObs = persistFailKeepOldWitness
  observation ambiguousPersistRecoverNewObs = ambiguousPersistRecoverNewWitness
  observation crashBeforeConfirmObs = crashBeforeConfirmWitness
  observation immediateHeartbeatCommitObs = immediateHeartbeatCommitWitness
  observation compactAfterApplyObs = compactAfterApplyWitness
  observation installSnapshotOnJoinerBeforeConfigObs = installSnapshotOnJoinerBeforeConfigWitness
  observation joinerRefusesEmptyCompactObs = joinerRefusesEmptyCompactWitness
  observation reconfigCompleteObs = reconfigCompleteWitness
  observation noopRecoversPriorCommitObs = noopRecoversPriorCommitWitness
  observation batchApplyWithNoOpObs = batchApplyWithNoOpWitness
  observation clientAckObs = clientAckWitness

  // ── Deterministic End-to-End Scenarios (`quint test`) ────────

  // Scenario 1: Elect s1 -> commit NoOp + Command("A") -> Path 2A heartbeat commit on s2 ->
  // compact s1 -> InstallSnapshot onto unconfigured joiner s4 -> restoreSnapshot -> reconfig C_old -> C_new
  run integratedEndToEndTest = {
    init
      .then(timeout("s1"))
      .then(persistOk("s1"))
      .then(deliverRVReq({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 }))
      .then(persistOk("s2"))
      .then(deliverRVResp({ term: 1, from: "s2", to: "s1", granted: true }))
      .then(persistOk("s1"))
      // s1 elected with NoOp@1; propose Command("A")@2
      .then(proposeCmd("s1", "A"))
      .then(persistOk("s1"))
      // Replicate [NoOp@1, A@2] to s2 with leaderCommit=0 -> s2 persists
      .then(deliverAEReq({
        term: 1, from: "s1", to: "s2", prevLogIdx: 0, prevLogTerm: 0,
        entries: [{ term: 1, payload: Noop }, { term: 1, payload: Command({ command: "A" }) }],
        leaderCommit: 0,
      }))
      .then(persistOk("s2"))
      // s1 receives s2's ack -> commits through 2 (Path 2A!)
      .then(deliverAEResp({
        term: 1, from: "s2", to: "s1", success: true, matchIdx: 2, conflictTerm: 0, conflictIndex: 1,
      }))
      // Path 2A heartbeat advances s2 commitIndex 0 -> 2 without persisting!
      .then(deliverAEReq({
        term: 1, from: "s1", to: "s2", prevLogIdx: 2, prevLogTerm: 1,
        entries: [], leaderCommit: 2,
      }))
      .expect(immediateHeartbeatCommitWitness and IntegratedSafety)
      // Stage 3 apply NoOp@1 and Command("A")@2 on s1 -> client ack + batchApplyWithNoOp!
      .then(applyNext("s1"))
      .then(applyNext("s1"))
      .expect(clientAckWitness and batchApplyWithNoOpWitness and IntegratedSafety)
      // s1 compacts through index 2, persists, then proposes C_old,new reconfiguration
      .then(compact("s1"))
      .then(persistOk("s1"))
      .expect(compactAfterApplyWitness and nodes.get("s1").durable.snapshotIndex == 2)
      .then(proposeConfig("s1"))
      .then(persistOk("s1"))
      // s4 rejects prevLogIdx=3, s1 backtracks 4 -> 3 -> 2 <= snapshotIndex=2 and sends InstallSnapshotReq!
      .then(deliverAEReq({
        term: 1, from: "s1", to: "s4", prevLogIdx: 3, prevLogTerm: 1, entries: [], leaderCommit: 2,
      }))
      .then(persistOk("s4"))
      .then(deliverAEResp({
        term: 1, from: "s4", to: "s1", success: false, matchIdx: 0, conflictTerm: 0, conflictIndex: 1,
      }))
      .then(deliverAEReq({
        term: 1, from: "s1", to: "s4", prevLogIdx: 2, prevLogTerm: 1,
        entries: [{ term: 1, payload: Config({ oldMembers: C_OLD_LIST, newMembers: C_NEW_LIST, inJoint: true }) }],
        leaderCommit: 2,
      }))
      .then(deliverAEResp({
        term: 1, from: "s4", to: "s1", success: false, matchIdx: 0, conflictTerm: 0, conflictIndex: 1,
      }))
      // s1 now sends InstallSnapshotReq(lastIncludedIndex=2) to unconfigured joiner s4!
      .then(deliverSnapReq({
        term: 1, from: "s1", to: "s4", lastIncludedIndex: 2, lastIncludedTerm: 1,
        snapHistory: [{ index: 2, command: "A" }], config: GENESIS_CFG,
      }))
      .then(persistOk("s4"))
      .expect(installSnapshotOnJoinerBeforeConfigWitness and nodes.get("s4").applyStatus == "restore_pending")
      .then(restoreSnapshot("s4"))
      .expect(nodes.get("s4").applyStatus == "synced" and nodes.get("s4").appliedHistory == [{ index: 2, command: "A" }] and IntegratedSafety)
  }

  // Scenario 2: Ambiguous post-rename persistence failure (`persistFail(true)`) + crashAndRecover + failApply recovery
  run ambiguousPersistAndFailApplyTest = {
    init
      .then(timeout("s1"))
      .then(persistFail("s1", true))
      .expect(nodes.get("s1").gatePhase == "halted" and nodes.get("s1").durable.currentTerm == 0 and nodes.get("s1").disk.currentTerm == 1 and IntegratedSafety)
      .then(crashAndRecover("s1"))
      .expect(ambiguousPersistRecoverNewWitness and nodes.get("s1").gatePhase == "ready" and nodes.get("s1").durable.currentTerm == 1 and IntegratedSafety)
      .then(timeout("s2"))
      .then(persistOk("s2"))
      .then(deliverRVReq({ term: 1, from: "s2", to: "s3", lastLogIdx: 0, lastLogTerm: 0 }))
      .then(persistFail("s3", false))
      .expect(persistFailKeepOldWitness and nodes.get("s3").gatePhase == "halted" and nodes.get("s3").disk.currentTerm == 0 and IntegratedSafety)
      .then(crashAndRecover("s3"))
      .expect(nodes.get("s3").gatePhase == "ready" and IntegratedSafety)
  }

  // Scenario 3: Observation precision — no false positives on same-term follower restart or
  // separately committed commands, while genuine prior-term NoOp recovery sets the witness.
  run observationPrecisionTest = {
    init
      .then(timeout("s1"))
      .then(persistOk("s1"))
      .then(deliverRVReq({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 }))
      .then(persistOk("s2"))
      .then(deliverRVResp({ term: 1, from: "s2", to: "s1", granted: true }))
      .then(persistOk("s1"))
      // s2 persists NoOp@1, s1 commits index 1 and applies NoOp@1 alone
      .then(deliverAEReq({
        term: 1, from: "s1", to: "s2", prevLogIdx: 0, prevLogTerm: 0,
        entries: [{ term: 1, payload: Noop }], leaderCommit: 0,
      }))
      .then(persistOk("s2"))
      .then(deliverAEResp({
        term: 1, from: "s2", to: "s1", success: true, matchIdx: 1, conflictTerm: 0, conflictIndex: 1,
      }))
      .then(applyNext("s1"))
      // Same-term follower restart on s2 followed by same-term heartbeat commit must NOT set noopRecoversPriorCommitWitness
      .then(crashAndRecover("s2"))
      .then(deliverAEReq({
        term: 1, from: "s1", to: "s2", prevLogIdx: 1, prevLogTerm: 1,
        entries: [], leaderCommit: 1,
      }))
      .expect(nodes.get("s2").commitIndex == 1 and not(noopRecoversPriorCommitWitness) and IntegratedSafety)
      // Separately proposing, committing, and applying Command("A")@2 after NoOp@1 finished must NOT set batchApplyWithNoOpWitness
      .then(proposeCmd("s1", "A"))
      .then(persistOk("s1"))
      .then(deliverAEReq({
        term: 1, from: "s1", to: "s2", prevLogIdx: 1, prevLogTerm: 1,
        entries: [{ term: 1, payload: Command({ command: "A" }) }], leaderCommit: 1,
      }))
      .then(persistOk("s2"))
      .then(deliverAEResp({
        term: 1, from: "s2", to: "s1", success: true, matchIdx: 2, conflictTerm: 0, conflictIndex: 1,
      }))
      .then(applyNext("s1"))
      .expect(nodes.get("s1").lastApplied == 2 and not(batchApplyWithNoOpWitness) and IntegratedSafety)
      // Now s2 wins Term 2 with [1:NoOp, 2:A, 3:NoOp] while s2.commitIndex == 1, replicates to s3,
      // and commits prior-term 2:A strictly via Term-2 election NoOp@3 -> MUST set noopRecoversPriorCommitWitness!
      .then(timeout("s2"))
      .then(persistOk("s2"))
      .then(deliverRVReq({ term: 2, from: "s2", to: "s3", lastLogIdx: 2, lastLogTerm: 1 }))
      .then(persistOk("s3"))
      .then(deliverRVResp({ term: 2, from: "s3", to: "s2", granted: true }))
      .then(persistOk("s2"))
      .then(deliverAEReq({
        term: 2, from: "s2", to: "s3", prevLogIdx: 2, prevLogTerm: 1,
        entries: [{ term: 2, payload: Noop }], leaderCommit: 1,
      }))
      .then(deliverAEResp({
        term: 2, from: "s3", to: "s2", success: false, matchIdx: 0, conflictTerm: 0, conflictIndex: 1,
      }))
      .then(deliverAEReq({
        term: 2, from: "s2", to: "s3", prevLogIdx: 1, prevLogTerm: 1,
        entries: [
          { term: 1, payload: Command({ command: "A" }) },
          { term: 2, payload: Noop },
        ],
        leaderCommit: 1,
      }))
      .then(deliverAEResp({
        term: 2, from: "s3", to: "s2", success: false, matchIdx: 0, conflictTerm: 0, conflictIndex: 1,
      }))
      .then(deliverAEReq({
        term: 2, from: "s2", to: "s3", prevLogIdx: 0, prevLogTerm: 0,
        entries: [
          { term: 1, payload: Noop },
          { term: 1, payload: Command({ command: "A" }) },
          { term: 2, payload: Noop },
        ],
        leaderCommit: 1,
      }))
      .then(persistOk("s3"))
      .then(deliverAEResp({
        term: 2, from: "s3", to: "s2", success: true, matchIdx: 3, conflictTerm: 0, conflictIndex: 1,
      }))
      .expect(nodes.get("s2").commitIndex == 3 and noopRecoversPriorCommitWitness and IntegratedSafety)
  }

  // Scenario 4: Overwritten pending client proposal must NOT be acknowledged on applyNext.
  run overwrittenProposalNotAckedTest = {
    init
      // s1 wins Term 1 (s1 + s2) -> [1:NoOp], proposes Command("A")@2 -> [1:NoOp, 1:A], never replicates A@2
      .then(timeout("s1"))
      .then(persistOk("s1"))
      .then(deliverRVReq({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 }))
      .then(persistOk("s2"))
      .then(deliverRVResp({ term: 1, from: "s2", to: "s1", granted: true }))
      .then(persistOk("s1"))
      .then(proposeCmd("s1", "A"))
      .then(persistOk("s1"))
      // s2 wins Term 2 (s2 + s3, both empty logs!) -> [2:NoOp], proposes Command("B")@2 -> [2:NoOp, 2:B]
      .then(timeout("s2"))
      .then(persistOk("s2"))
      .then(deliverRVReq({ term: 2, from: "s2", to: "s3", lastLogIdx: 0, lastLogTerm: 0 }))
      .then(persistOk("s3"))
      .then(deliverRVResp({ term: 2, from: "s3", to: "s2", granted: true }))
      .then(persistOk("s2"))
      .then(proposeCmd("s2", "B"))
      .then(persistOk("s2"))
      // s2 replicates [2:NoOp, 2:B] to s3 and commits index 2
      .then(deliverAEReq({
        term: 2, from: "s2", to: "s3", prevLogIdx: 0, prevLogTerm: 0,
        entries: [{ term: 2, payload: Noop }, { term: 2, payload: Command({ command: "B" }) }],
        leaderCommit: 0,
      }))
      .then(persistOk("s3"))
      .then(deliverAEResp({
        term: 2, from: "s3", to: "s2", success: true, matchIdx: 2, conflictTerm: 0, conflictIndex: 1,
      }))
      // s2 replicates [2:NoOp, 2:B] (with leaderCommit=2) to s1, overwriting s1's [1:NoOp, 1:A] while
      // s1 still holds pendingProposals[2] = { index: 2, term: 1, command: "A" }!
      .then(deliverAEReq({
        term: 2, from: "s2", to: "s1", prevLogIdx: 0, prevLogTerm: 0,
        entries: [{ term: 2, payload: Noop }, { term: 2, payload: Command({ command: "B" }) }],
        leaderCommit: 2,
      }))
      .then(persistOk("s1"))
      // s1 applies index 1 (2:NoOp) and index 2 (2:B): overwritten proposal A@t1 MUST NOT be acked!
      .then(applyNext("s1"))
      .then(applyNext("s1"))
      .expect(
        nodes.get("s1").lastApplied == 2 and
        nodes.get("s1").appliedHistory == [{ index: 2, command: "B" }] and
        ackedClientWrites == Set() and
        IntegratedSafety
      )
  }
}
