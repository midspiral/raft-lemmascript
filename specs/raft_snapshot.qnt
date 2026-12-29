// Raft §7 — Log Compaction & InstallSnapshot Protocol
//
// Imports offset-translated snapshot contracts from `src/raft.contracts.qnt`:
//   - `snapLastLogIndex`, `snapLastLogTerm`, `snapTermAt`, `snapPrevLogMatches`
//   - `canCompactLog_valid`, `compactLogSuffix_requires`/`_ensures`
//   - `canAcceptSnapshot_valid`, `installSnapshotSuffix_requires`/`_ensures`
//   - `canGrantVote_valid`, `isQuorum_valid`, `computeCommitIndex_valid`
//
// Models local compaction racing with elections, AppendEntries replication,
// InstallSnapshot (both suffix-discard and §7 Step 6 suffix-retention), and
// stale-leader snapshot attempts.

module raft_snapshot {
  import search.* from "./search"

  pure val NODES: List[str] = ["s1", "s2", "s3"]
  pure val NODE_SET: Set[str] = Set("s1", "s2", "s3")
  pure val CLUSTER_SIZE: int = 3
  pure val COMMANDS: Set[str] = Set("A", "B")
  pure val MAX_TERM: int = 4
  pure val MAX_LOGICAL_LEN: int = 4

  pure val CLUSTER_CFG: ClusterConfig = {
    oldMembers: NODES,
    newMembers: NODES,
    inJoint: false,
  }

  type SNode = {
    currentTerm: int,
    votedFor: str,
    snapshotIndex: int,
    snapshotTerm: int,
    snapshotConfig: ClusterConfig,
    log: List[LogEntry], // suffix entries for logical indices (snapshotIndex + 1 .. snapshotIndex + log.length())
    role: str,
    commitIndex: int,    // logical 1-based commit index (>= snapshotIndex)
    lastApplied: int,    // logical 1-based applied index (snapshotIndex <= lastApplied <= commitIndex)
    matchIndex: str -> int,
  }

  pure val ZERO_MATCH: str -> int = NODE_SET.mapBy(_ => 0)

  pure val INIT_NODE: SNode = {
    currentTerm: 0,
    votedFor: "",
    snapshotIndex: 0,
    snapshotTerm: 0,
    snapshotConfig: CLUSTER_CFG,
    log: [],
    role: "follower",
    commitIndex: 0,
    lastApplied: 0,
    matchIndex: ZERO_MATCH,
  }

  pure def max2(a: int, b: int): int = if (a > b) a else b

  pure def matchList(m: str -> int): List[int] =
    NODES.foldl([], (acc, id) => acc.append(m.get(id)))

  pure def logicalLen(n: SNode): int =
    snapLastLogIndex(n.snapshotIndex, n.log)

  // Offset-adjusted match indices relative to `n.snapshotIndex` so `computeCommitIndex_valid`
  // operates directly over the suffix `n.log` with zero code duplication!
  pure def relMatchList(m: str -> int, snapIdx: int): List[int] =
    NODES.foldl([], (acc, id) => {
      val v = m.get(id) - snapIdx
      acc.append(if (v > 0) v else 0)
    })

  pure def entryAtLogical(n: SNode, idx: int): LogEntry =
    n.log[idx - n.snapshotIndex - 1]

  pure def recordLogicalEntries(
    m: int -> LogEntry,
    n: SNode,
    oldC: int,
    newC: int,
  ): int -> LogEntry =
    (oldC + 1).to(newC).fold(m, (acc, idx) =>
      if (idx <= n.snapshotIndex or idx.in(acc.keys())) acc
      else acc.put(idx, entryAtLogical(n, idx))
    )

  pure def hasLogicalConflict(
    m: int -> LogEntry,
    n: SNode,
    oldC: int,
    newC: int,
  ): bool =
    (oldC + 1).to(newC).exists(idx =>
      idx > n.snapshotIndex and idx.in(m.keys()) and m.get(idx) != entryAtLogical(n, idx)
    )

  var nodes: str -> SNode
  var leadersByTerm: int -> Set[str]
  var committedEntry: int -> LogEntry
  var commitConflict: bool
  var snapshotViolated: bool
  var contractsOk: bool

  // Non-vacuity witnesses
  var compactedWitness: bool
  var installedSnapshotWitness: bool
  var snapshotRetainedSuffixWitness: bool

  action init = all {
    nodes' = NODE_SET.mapBy(_ => INIT_NODE),
    leadersByTerm' = Map(),
    committedEntry' = Map(),
    commitConflict' = false,
    snapshotViolated' = false,
    contractsOk' = true,
    compactedWitness' = false,
    installedSnapshotWitness' = false,
    snapshotRetainedSuffixWitness' = false,
  }

  // Election using snapshot-aware `snapLastLogIndex` / `snapLastLogTerm`
  action elect(cand: str, term: int, peer: str): bool = {
    val c = nodes.get(cand)
    val p = nodes.get(peer)
    val cLastIdx = snapLastLogIndex(c.snapshotIndex, c.log)
    val cLastTerm = snapLastLogTerm(c.snapshotIndex, c.snapshotTerm, c.log)
    val pLastIdx = snapLastLogIndex(p.snapshotIndex, p.log)
    val pLastTerm = snapLastLogTerm(p.snapshotIndex, p.snapshotTerm, p.log)
    val selfOk = term >= c.currentTerm and (term > c.currentTerm or c.votedFor == "" or c.votedFor == cand)
    val peerOk = term >= p.currentTerm and
                 (term > p.currentTerm or p.votedFor == "" or p.votedFor == cand) and
                 isLogUpToDate(cLastTerm, cLastIdx, pLastTerm, pLastIdx)
    all {
      cand.in(NODE_SET),
      peer.in(NODE_SET),
      cand != peer,
      term >= 1 and term <= MAX_TERM,
      selfOk,
      peerOk,
      val cNext: SNode = {
        ...c,
        currentTerm: max2(c.currentTerm, term),
        votedFor: cand,
        role: "leader",
        matchIndex: ZERO_MATCH.set(cand, cLastIdx),
      }
      val pNext: SNode = {
        ...p,
        currentTerm: max2(p.currentTerm, term),
        votedFor: cand,
        role: "follower",
        matchIndex: ZERO_MATCH,
      }
      val prevL = if (term.in(leadersByTerm.keys())) leadersByTerm.get(term) else Set()
      all {
        nodes' = nodes.set(cand, cNext).set(peer, pNext),
        leadersByTerm' = leadersByTerm.put(term, prevL.union(Set(cand))),
        committedEntry' = committedEntry,
        commitConflict' = commitConflict,
        snapshotViolated' = snapshotViolated,
        contractsOk' = contractsOk,
        compactedWitness' = compactedWitness,
        installedSnapshotWitness' = installedSnapshotWitness,
        snapshotRetainedSuffixWitness' = snapshotRetainedSuffixWitness,
      },
    }
  }

  action clientRequest(leader: str, cmd: str): bool = {
    val n = nodes.get(leader)
    val nextLog = n.log.append({ term: n.currentTerm, payload: Command({ command: cmd }) })
    val newLogicalLen = snapLastLogIndex(n.snapshotIndex, nextLog)
    all {
      leader.in(NODE_SET),
      n.role == "leader",
      logicalLen(n) < MAX_LOGICAL_LEN,
      nodes' = nodes.set(leader, { ...n, log: nextLog, matchIndex: n.matchIndex.set(leader, newLogicalLen) }),
      leadersByTerm' = leadersByTerm,
      committedEntry' = committedEntry,
      commitConflict' = commitConflict,
      snapshotViolated' = snapshotViolated,
      contractsOk' = contractsOk,
      compactedWitness' = compactedWitness,
      installedSnapshotWitness' = installedSnapshotWitness,
      snapshotRetainedSuffixWitness' = snapshotRetainedSuffixWitness,
    }
  }

  // Replicate suffix entries from leader's `prevLogicalIdx >= leader.snapshotIndex`
  action replicate(leader: str, target: str, prevLogicalIdx: int): bool = {
    val l = nodes.get(leader)
    val t = nodes.get(target)
    val lLen = logicalLen(l)
    val prevTerm = snapTermAt(l.snapshotIndex, l.snapshotTerm, l.log, prevLogicalIdx)
    val sliceOffset = prevLogicalIdx - l.snapshotIndex
    val entries = l.log.slice(sliceOffset, l.log.length())
    val matches = l.currentTerm >= t.currentTerm and
                  snapPrevLogMatches(t.snapshotIndex, t.snapshotTerm, t.log, prevLogicalIdx, prevTerm)
    all {
      leader.in(NODE_SET),
      target.in(NODE_SET),
      leader != target,
      l.role == "leader",
      prevLogicalIdx >= l.snapshotIndex and prevLogicalIdx <= lLen,
      prevLogicalIdx >= t.snapshotIndex,
      matches,
      val tLocalPrev = prevLogicalIdx - t.snapshotIndex
      val conflict = findFirstConflict(t.log, tLocalPrev, entries)
      val nextSuffix =
        if (conflict == entries.length()) t.log
        else t.log.slice(0, tLocalPrev + conflict).concat(entries.slice(conflict, entries.length()))
      val newTargetLen = snapLastLogIndex(t.snapshotIndex, nextSuffix)
      val oldC = if (t.commitIndex <= newTargetLen) t.commitIndex else newTargetLen
      val nextC = advanceFollowerCommit(oldC, l.commitIndex, newTargetLen)
      val tNext: SNode = {
        ...t,
        currentTerm: max2(t.currentTerm, l.currentTerm),
        votedFor: if (l.currentTerm > t.currentTerm) "" else t.votedFor,
        role: "follower",
        log: nextSuffix,
        commitIndex: nextC,
        matchIndex: ZERO_MATCH,
      }
      val lNext: SNode = {
        ...l,
        matchIndex: l.matchIndex.set(target, max2(l.matchIndex.get(target), lLen)),
      }
      val newConf = hasLogicalConflict(committedEntry, tNext, oldC, nextC)
      all {
        nodes' = nodes.set(target, tNext).set(leader, lNext),
        leadersByTerm' = leadersByTerm,
        committedEntry' = recordLogicalEntries(committedEntry, tNext, oldC, nextC),
        commitConflict' = (commitConflict or newConf),
        snapshotViolated' = snapshotViolated,
        contractsOk' = contractsOk,
        compactedWitness' = compactedWitness,
        installedSnapshotWitness' = installedSnapshotWitness,
        snapshotRetainedSuffixWitness' = snapshotRetainedSuffixWitness,
      },
    }
  }

  // Leader advances commitIndex using offset-adjusted `computeCommitIndex_valid`
  action advanceCommit(leader: str): bool = {
    val n = nodes.get(leader)
    val relCommit = n.commitIndex - n.snapshotIndex
    val relMatches = relMatchList(n.matchIndex, n.snapshotIndex)
    val validRel = computeCommitIndex_valid(n.log, relMatches, CLUSTER_SIZE, n.currentTerm, relCommit)
    all {
      leader.in(NODE_SET),
      n.role == "leader",
      n.commitIndex < logicalLen(n),
      validRel.size() > 0,
      nondet nextRelCommit = validRel.oneOf()
      val nextCommit = n.snapshotIndex + nextRelCommit
      val updated: SNode = { ...n, commitIndex: nextCommit }
      val newConf = hasLogicalConflict(committedEntry, updated, n.commitIndex, nextCommit)
      all {
        nodes' = nodes.set(leader, updated),
        leadersByTerm' = leadersByTerm,
        committedEntry' = recordLogicalEntries(committedEntry, updated, n.commitIndex, nextCommit),
        commitConflict' = (commitConflict or newConf),
        snapshotViolated' = snapshotViolated,
        contractsOk' = contractsOk,
        compactedWitness' = compactedWitness,
        installedSnapshotWitness' = installedSnapshotWitness,
        snapshotRetainedSuffixWitness' = snapshotRetainedSuffixWitness,
      }
    }
  }

  // Apply one committed entry so `lastApplied` advances toward `commitIndex`
  action applyCommitted(id: str): bool = {
    val n = nodes.get(id)
    all {
      id.in(NODE_SET),
      n.lastApplied < n.commitIndex,
      nodes' = nodes.set(id, { ...n, lastApplied: n.lastApplied + 1 }),
      leadersByTerm' = leadersByTerm,
      committedEntry' = committedEntry,
      commitConflict' = commitConflict,
      snapshotViolated' = snapshotViolated,
      contractsOk' = contractsOk,
      compactedWitness' = compactedWitness,
      installedSnapshotWitness' = installedSnapshotWitness,
      snapshotRetainedSuffixWitness' = snapshotRetainedSuffixWitness,
    }
  }

  // Local log compaction via LemmaScript's `canCompactLog_valid` + `compactLogSuffix`
  action compact(id: str, compactTo: int, snapAppliedIdx: int): bool = {
    val n = nodes.get(id)
    val reqOk = canCompactLog_requires(
      n.snapshotIndex,
      n.commitIndex,
      n.lastApplied,
      snapAppliedIdx,
      n.snapshotConfig,
      n.log,
      compactTo,
    )
    val validCompact = canCompactLog_valid(
      lastConfigOffsetInPrefix,
      n.snapshotIndex,
      n.commitIndex,
      n.lastApplied,
      snapAppliedIdx,
      n.snapshotConfig,
      n.log,
      compactTo,
    )
    all {
      id.in(NODE_SET),
      compactTo >= 0 and compactTo <= logicalLen(n),
      snapAppliedIdx >= 0 and snapAppliedIdx <= logicalLen(n),
      validCompact.size() > 0,
      nondet allowed = validCompact.oneOf()
      if (allowed) {
        val badRegression = compactTo <= n.snapshotIndex
        val badUncommitted = compactTo > n.commitIndex
        val badUnapplied = compactTo > n.lastApplied
        val badSnapMismatch = compactTo != snapAppliedIdx
        val badConfig =
          not(badRegression) and not(badUncommitted) and
          not(hasValidConfigAfterPrefix(lastConfigOffsetInPrefix, n.snapshotConfig, n.log, compactTo - n.snapshotIndex))
        if (badRegression or badUncommitted or badUnapplied or badSnapMismatch or badConfig) {
          all {
            nodes' = nodes,
            leadersByTerm' = leadersByTerm,
            committedEntry' = committedEntry,
            commitConflict' = commitConflict,
            snapshotViolated' = true,
            contractsOk' = (contractsOk and reqOk),
            compactedWitness' = compactedWitness,
            installedSnapshotWitness' = installedSnapshotWitness,
            snapshotRetainedSuffixWitness' = snapshotRetainedSuffixWitness,
          }
        } else {
          val newSnapTerm = snapTermAt(n.snapshotIndex, n.snapshotTerm, n.log, compactTo)
          val newSuffix = n.log.slice(compactTo - n.snapshotIndex, n.log.length())
          val sufOk = compactLogSuffix_requires(n.snapshotIndex, n.log, compactTo) and
                      compactLogSuffix_ensures(n.snapshotIndex, n.log, compactTo, newSuffix)
          val updated: SNode = {
            ...n,
            snapshotIndex: compactTo,
            snapshotTerm: newSnapTerm,
            log: newSuffix,
          }
          all {
            nodes' = nodes.set(id, updated),
            leadersByTerm' = leadersByTerm,
            committedEntry' = committedEntry,
            commitConflict' = commitConflict,
            snapshotViolated' = snapshotViolated,
            contractsOk' = (contractsOk and reqOk and sufOk),
            compactedWitness' = true,
            installedSnapshotWitness' = installedSnapshotWitness,
            snapshotRetainedSuffixWitness' = snapshotRetainedSuffixWitness,
          }
        }
      } else all {
        nodes' = nodes,
        leadersByTerm' = leadersByTerm,
        committedEntry' = committedEntry,
        commitConflict' = commitConflict,
        snapshotViolated' = snapshotViolated,
        contractsOk' = (contractsOk and reqOk),
        compactedWitness' = compactedWitness,
        installedSnapshotWitness' = installedSnapshotWitness,
        snapshotRetainedSuffixWitness' = snapshotRetainedSuffixWitness,
      },
    }
  }

  // InstallSnapshot RPC from `leader` (possibly stale!) to `target` via `canAcceptSnapshot_valid`
  action installSnapshot(leader: str, target: str): bool = {
    val l = nodes.get(leader)
    val t = nodes.get(target)
    val accReq = canAcceptSnapshot_requires(
      t.currentTerm,
      l.currentTerm,
      t.snapshotIndex,
      t.commitIndex,
      l.snapshotIndex,
      l.snapshotConfig,
    )
    val validAcc = canAcceptSnapshot_valid(
      t.currentTerm,
      l.currentTerm,
      t.snapshotIndex,
      t.commitIndex,
      l.snapshotIndex,
      l.snapshotConfig,
    )
    all {
      leader.in(NODE_SET),
      target.in(NODE_SET),
      leader != target,
      l.role == "leader",
      l.snapshotIndex > 0,
      validAcc.size() > 0,
      nondet accepted = validAcc.oneOf()
      if (accepted) {
        val badStale = l.currentTerm < t.currentTerm
        val badRegressSnap = l.snapshotIndex <= t.snapshotIndex
        val badRegressCommit = l.snapshotIndex <= t.commitIndex
        val badConfig = not(isValidVotingConfig(l.snapshotConfig))
        if (badStale or badRegressSnap or badRegressCommit or badConfig) {
          all {
            nodes' = nodes,
            leadersByTerm' = leadersByTerm,
            committedEntry' = committedEntry,
            commitConflict' = commitConflict,
            snapshotViolated' = true,
            contractsOk' = (contractsOk and accReq),
            compactedWitness' = compactedWitness,
            installedSnapshotWitness' = installedSnapshotWitness,
            snapshotRetainedSuffixWitness' = snapshotRetainedSuffixWitness,
          }
        } else {
          val retains =
            l.snapshotIndex <= logicalLen(t) and
            t.log[l.snapshotIndex - t.snapshotIndex - 1].term == l.snapshotTerm
          val nextSuffix =
            if (retains) t.log.slice(l.snapshotIndex - t.snapshotIndex, t.log.length())
            else []
          val sufOk = installSnapshotSuffix_requires(t.snapshotIndex, t.log, l.snapshotIndex, l.snapshotTerm) and
                      installSnapshotSuffix_ensures(t.snapshotIndex, t.log, l.snapshotIndex, l.snapshotTerm, nextSuffix)
          val tNext: SNode = {
            ...t,
            currentTerm: max2(t.currentTerm, l.currentTerm),
            votedFor: if (l.currentTerm > t.currentTerm) "" else t.votedFor,
            role: "follower",
            snapshotIndex: l.snapshotIndex,
            snapshotTerm: l.snapshotTerm,
            snapshotConfig: l.snapshotConfig,
            log: nextSuffix,
            commitIndex: max2(t.commitIndex, l.snapshotIndex),
            lastApplied: max2(t.lastApplied, l.snapshotIndex),
            matchIndex: ZERO_MATCH,
          }
          val lNext: SNode = {
            ...l,
            matchIndex: l.matchIndex.set(target, max2(l.matchIndex.get(target), l.snapshotIndex)),
          }
          all {
            nodes' = nodes.set(target, tNext).set(leader, lNext),
            leadersByTerm' = leadersByTerm,
            committedEntry' = committedEntry,
            commitConflict' = commitConflict,
            snapshotViolated' = snapshotViolated,
            contractsOk' = (contractsOk and accReq and sufOk),
            compactedWitness' = compactedWitness,
            installedSnapshotWitness' = true,
            snapshotRetainedSuffixWitness' = (snapshotRetainedSuffixWitness or (retains and nextSuffix.length() > 0)),
          }
        }
      } else all {
        nodes' = nodes,
        leadersByTerm' = leadersByTerm,
        committedEntry' = committedEntry,
        commitConflict' = commitConflict,
        snapshotViolated' = snapshotViolated,
        contractsOk' = (contractsOk and accReq),
        compactedWitness' = compactedWitness,
        installedSnapshotWitness' = installedSnapshotWitness,
        snapshotRetainedSuffixWitness' = snapshotRetainedSuffixWitness,
      },
    }
  }

  action step = any {
    {
      nondet cand = NODE_SET.oneOf()
      nondet peer = NODE_SET.exclude(Set(cand)).oneOf()
      val hi = max2(nodes.get(cand).currentTerm, nodes.get(peer).currentTerm)
      val candTerms = Set(max2(1, hi), hi + 1).filter(t => t >= 1 and t <= MAX_TERM)
      all {
        candTerms.size() > 0,
        nondet term = candTerms.oneOf()
        elect(cand, term, peer),
      }
    },
    all {
      val leaders = NODE_SET.filter(id => nodes.get(id).role == "leader" and logicalLen(nodes.get(id)) < MAX_LOGICAL_LEN)
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        nondet cmd = COMMANDS.oneOf()
        clientRequest(leader, cmd),
      },
    },
    all {
      val leaders = NODE_SET.filter(id => nodes.get(id).role == "leader" and nodes.get(id).log.length() > 0)
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        nondet target = NODE_SET.exclude(Set(leader)).oneOf()
        val l = nodes.get(leader)
        val t = nodes.get(target)
        val lo = max2(l.snapshotIndex, t.snapshotIndex)
        val hi = logicalLen(l)
        all {
          lo <= hi,
          nondet prevIdx = lo.to(hi).oneOf()
          replicate(leader, target, prevIdx),
        },
      },
    },
    all {
      val leaders = NODE_SET.filter(id => nodes.get(id).role == "leader" and nodes.get(id).commitIndex < logicalLen(nodes.get(id)))
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        advanceCommit(leader),
      },
    },
    all {
      val applyable = NODE_SET.filter(id => nodes.get(id).lastApplied < nodes.get(id).commitIndex)
      all {
        applyable.size() > 0,
        nondet id = applyable.oneOf()
        applyCommitted(id),
      },
    },
    all {
      val compactable = NODE_SET.filter(id => logicalLen(nodes.get(id)) > 0)
      all {
        compactable.size() > 0,
        nondet id = compactable.oneOf()
        val n = nodes.get(id)
        nondet compactTo = 0.to(logicalLen(n)).oneOf()
        nondet snapAppliedIdx = Set(n.lastApplied, compactTo).oneOf()
        compact(id, compactTo, snapAppliedIdx),
      },
    },
    all {
      val snapLeaders = NODE_SET.filter(id => nodes.get(id).role == "leader" and nodes.get(id).snapshotIndex > 0)
      all {
        snapLeaders.size() > 0,
        nondet leader = snapLeaders.oneOf()
        nondet target = NODE_SET.exclude(Set(leader)).oneOf()
        installSnapshot(leader, target),
      },
    },
  }

  // ── Snapshot Safety Invariants ───────────────────────────────

  val SnapshotBoundsInv =
    not(snapshotViolated) and
    NODE_SET.forall(s => {
      val n = nodes.get(s)
      0 <= n.snapshotIndex and
      n.snapshotIndex <= n.lastApplied and
      n.lastApplied <= n.commitIndex and
      n.commitIndex <= logicalLen(n) and
      isValidVotingConfig(n.snapshotConfig) and
      (n.snapshotIndex > 0 implies (
        n.snapshotIndex.in(committedEntry.keys()) and
        n.snapshotTerm == committedEntry.get(n.snapshotIndex).term
      ))
    })

  val SnapshotStateMachineSafetyInv =
    not(commitConflict) and
    NODE_SET.forall(s => {
      val n = nodes.get(s)
      (n.snapshotIndex + 1).to(n.commitIndex).forall(idx =>
        idx.in(committedEntry.keys()) and entryAtLogical(n, idx) == committedEntry.get(idx)
      )
    })

  val SnapshotSafety =
    contractsOk and
    SnapshotBoundsInv and
    SnapshotStateMachineSafetyInv

  observation compactedObs = compactedWitness
  observation installedSnapshotObs = installedSnapshotWitness
  observation snapshotRetainedSuffixObs = snapshotRetainedSuffixWitness

  // ── Deterministic Snapshot Scenario Test ─────────────────────

  run compactAndInstallWithSuffixRetentionTest = {
    init
      .then(elect("s1", 1, "s2"))
      .then(clientRequest("s1", "A"))
      .then(clientRequest("s1", "B"))
      .then(replicate("s1", "s2", 0))
      .then(advanceCommit("s1"))
      .expect(nodes.get("s1").commitIndex == 2)
      .then(applyCommitted("s1"))
      .expect(nodes.get("s1").lastApplied == 1)
      // s1 compacts through index 1 at matching applied index 1, keeping suffix [(1, "B")]
      .then(compact("s1", 1, 1))
      .expect(nodes.get("s1").snapshotIndex == 1 and nodes.get("s1").log.length() == 1 and compactedWitness)
      // InstallSnapshot to s3 (empty log -> discards/sets snapshotIndex=1)
      .then(installSnapshot("s1", "s3"))
      .expect(nodes.get("s3").snapshotIndex == 1 and nodes.get("s3").commitIndex == 1 and installedSnapshotWitness)
      // InstallSnapshot to s2 (already has [(1,"A"), (1,"B")] -> §7 Step 6 RETAINS [(1,"B")]!)
      .then(installSnapshot("s1", "s2"))
      .expect(nodes.get("s2").snapshotIndex == 1 and nodes.get("s2").log.length() == 1 and snapshotRetainedSuffixWitness and SnapshotSafety)
  }
}
