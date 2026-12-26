// Raft §6 — Joint-Consensus Dynamic Membership Changes (C_old -> C_old,new -> C_new)
//
// Contains two protocol modules aligned with `RaftNode`'s joining-node semantics
// (`initialMembers: []` / `join: true`):
//   1. `raft_membership`: 3-node swap {s1,s2,s3} -> ({s1,s2,s3}, {s3,s4,s5}) -> {s3,s4,s5}
//      where {s1,s2} and {s4,s5} are disjoint majorities.
//   2. `raft_expansion`:  3-to-5 expansion {s1,s2,s3} -> ({s1,s2,s3}, {s1,s2,s3,s4,s5}) -> {s1,s2,s3,s4,s5}
//      where {s1,s2} (2/3 of C_old) and {s3,s4,s5} (3/5 of C_new) are disjoint majorities!
//
// In both modules, every node's active `ClusterConfig` is derived directly from its
// bootstrap config and the actual `Config({ oldMembers, newMembers, inJoint })` payloads
// in its log via LemmaScript-verified `lastConfigOffsetInPrefix`. Joining nodes `s4` and
// `s5` initialize with `EMPTY_CFG` (non-voting until they replicate a valid `Config` entry,
// while still able to answer `RequestVote` RPCs from `C_old,new` candidates).
// Running `lemmascript-quint mutate` on `isJointQuorum` drops either quorum conjunct
// and automatically rediscovers the Raft §6 split-brain bug!

module raft_membership {
  import raft_contracts.* from "../src/raft.contracts"

  pure val ALL_NODES: Set[str] = Set("s1", "s2", "s3", "s4", "s5")
  pure val C_OLD_LIST: List[str] = ["s1", "s2", "s3"]
  pure val C_OLD: Set[str] = Set("s1", "s2", "s3")
  pure val C_NEW_LIST: List[str] = ["s3", "s4", "s5"]
  pure val C_NEW: Set[str] = Set("s3", "s4", "s5")
  pure val MAX_TERM: int = 4
  pure val MAX_LOG: int = 4

  pure val INIT_CFG_OLD: ClusterConfig = {
    oldMembers: C_OLD_LIST,
    newMembers: C_OLD_LIST,
    inJoint: false,
  }
  pure val EMPTY_CFG: ClusterConfig = {
    oldMembers: [],
    newMembers: [],
    inJoint: false,
  }

  pure val JOINT_ENTRY_PAYLOAD: EntryPayload =
    Config({ oldMembers: C_OLD_LIST, newMembers: C_NEW_LIST, inJoint: true })
  pure val DATA_ENTRY_PAYLOAD: EntryPayload =
    Command({ command: "DATA" })

  type MNode = {
    currentTerm: int,
    votedFor: str,
    log: List[LogEntry],
    role: str,
    commitIndex: int,
    config: ClusterConfig,
    lastConfigIndex: int,
    matchIndex: str -> int,
  }

  pure val ZERO_MATCH: str -> int = ALL_NODES.mapBy(_ => 0)

  pure def initNodeFor(id: str): MNode = {
    currentTerm: 0,
    votedFor: "",
    log: [],
    role: "follower",
    commitIndex: 0,
    config: if (id.in(C_OLD)) INIT_CFG_OLD else EMPTY_CFG,
    lastConfigIndex: 0,
    matchIndex: ZERO_MATCH,
  }

  pure def max2(a: int, b: int): int = if (a > b) a else b

  pure def listToSet(xs: List[str]): Set[str] =
    xs.foldl(Set(), (acc, x) => acc.union(Set(x)))

  pure def configOfLog(id: str, log: List[LogEntry]): ClusterConfig = {
    val off = lastConfigOffsetInPrefix(log, log.length())
    if (off < 0) (if (id.in(C_OLD)) INIT_CFG_OLD else EMPTY_CFG)
    else {
      oldMembers: EntryPayload_oldMembers(log[off].payload),
      newMembers: EntryPayload_newMembers(log[off].payload),
      inJoint: EntryPayload_inJoint(log[off].payload),
    }
  }

  pure def lastConfigIdxOfLog(log: List[LogEntry]): int = {
    val off = lastConfigOffsetInPrefix(log, log.length())
    if (off < 0) 0 else off + 1
  }

  pure def isVotingMember(id: str, cfg: ClusterConfig): bool =
    isValidVotingConfig(cfg) and (
      id.in(listToSet(cfg.oldMembers)) or
      (cfg.inJoint and id.in(listToSet(cfg.newMembers)))
    )

  pure def matchListFor(m: str -> int, members: List[str]): List[int] =
    members.foldl([], (acc, id) => acc.append(m.get(id)))

  pure def votersSatisfyConfig(voters: Set[str], cfg: ClusterConfig): Set[bool] =
    if (not(isValidVotingConfig(cfg))) Set(false)
    else {
      val oldSet = listToSet(cfg.oldMembers)
      val newSet = listToSet(cfg.newMembers)
      val oldSz = cfg.oldMembers.length()
      val newSz = if (cfg.inJoint) cfg.newMembers.length() else oldSz
      val oldVotes = voters.intersect(oldSet).size()
      val newVotes = if (cfg.inJoint) voters.intersect(newSet).size() else oldVotes
      isJointQuorum_valid(oldVotes, oldSz, newVotes, newSz, cfg.inJoint)
    }

  pure def recordEntries(m: int -> LogEntry, log: List[LogEntry], oldC: int, newC: int): int -> LogEntry =
    (oldC + 1).to(newC).fold(m, (acc, idx) =>
      if (idx.in(acc.keys())) acc else acc.put(idx, log[idx - 1])
    )

  pure def hasConflict(m: int -> LogEntry, log: List[LogEntry], oldC: int, newC: int): bool =
    (oldC + 1).to(newC).exists(idx => idx.in(m.keys()) and m.get(idx) != log[idx - 1])

  var nodes: str -> MNode
  var leadersByTerm: int -> Set[str]
  var committedEntry: int -> LogEntry
  var commitConflict: bool
  var contractsOk: bool

  // Non-vacuity witnesses
  var jointEnteredWitness: bool
  var jointElectionWitness: bool
  var newConfigCommittedWitness: bool
  var newClusterLeaderWitness: bool

  action init = all {
    nodes' = ALL_NODES.mapBy(id => initNodeFor(id)),
    leadersByTerm' = Map(),
    committedEntry' = Map(),
    commitConflict' = false,
    contractsOk' = true,
    jointEnteredWitness' = false,
    jointElectionWitness' = false,
    newConfigCommittedWitness' = false,
    newClusterLeaderWitness' = false,
  }

  // Election where candidate `cand` gathers votes from `voters` (must satisfy `cand`'s payload-derived config via `isJointQuorum_valid`!)
  action elect(cand: str, term: int, voters: Set[str]): bool = {
    val c = nodes.get(cand)
    val cAllowed = isVotingMember(cand, c.config)
    val allGrant = voters.forall(v => {
      val vn = nodes.get(v)
      canGrantVote(vn.currentTerm, vn.votedFor, vn.log, term, cand, lastLogIndex(c.log), lastLogTerm(c.log))
    })
    val qValid = votersSatisfyConfig(voters, c.config)
    all {
      cand.in(ALL_NODES),
      cAllowed,
      cand.in(voters),
      term > c.currentTerm,
      term >= 1 and term <= MAX_TERM,
      allGrant,
      qValid.size() > 0,
      nondet isQ = qValid.oneOf()
      all {
        isQ,
        val updatedNodes = ALL_NODES.mapBy(id => {
          val n = nodes.get(id)
          if (id == cand) {
            ...n,
            currentTerm: max2(n.currentTerm, term),
            votedFor: cand,
            role: "leader",
            matchIndex: ZERO_MATCH.set(cand, n.log.length()),
          } else if (id.in(voters)) {
            ...n,
            currentTerm: max2(n.currentTerm, term),
            votedFor: cand,
            role: "follower",
            matchIndex: ZERO_MATCH,
          } else n
        })
        val prevL = if (term.in(leadersByTerm.keys())) leadersByTerm.get(term) else Set()
        val isNewOnlyLeader =
          not(c.config.inJoint) and
          listToSet(c.config.oldMembers) == C_NEW and
          cand.in(Set("s4", "s5"))
        all {
          nodes' = updatedNodes,
          leadersByTerm' = leadersByTerm.put(term, prevL.union(Set(cand))),
          committedEntry' = committedEntry,
          commitConflict' = commitConflict,
          contractsOk' = contractsOk,
          jointEnteredWitness' = jointEnteredWitness,
          jointElectionWitness' = (jointElectionWitness or c.config.inJoint),
          newConfigCommittedWitness' = newConfigCommittedWitness,
          newClusterLeaderWitness' = (newClusterLeaderWitness or isNewOnlyLeader),
        },
      },
    }
  }

  // Leader initiates Joint Consensus C_old,new using `canStartConfigChange_valid`
  action startJointConfig(leader: str): bool = {
    val n = nodes.get(leader)
    val validStart = canStartConfigChange_valid(n.role == "leader", n.config.inJoint, n.commitIndex, n.lastConfigIndex)
    all {
      leader.in(ALL_NODES),
      n.role == "leader",
      not(n.config.inJoint),
      listToSet(n.config.oldMembers) == C_OLD,
      n.log.length() < MAX_LOG,
      validStart.size() > 0,
      nondet ok = validStart.oneOf()
      all {
        ok,
        val nextLog = n.log.append({ term: n.currentTerm, payload: JOINT_ENTRY_PAYLOAD })
        val updated: MNode = {
          ...n,
          log: nextLog,
          config: configOfLog(leader, nextLog),
          lastConfigIndex: lastConfigIdxOfLog(nextLog),
          matchIndex: n.matchIndex.set(leader, nextLog.length()),
        }
        all {
          nodes' = nodes.set(leader, updated),
          leadersByTerm' = leadersByTerm,
          committedEntry' = committedEntry,
          commitConflict' = commitConflict,
          contractsOk' = contractsOk,
          jointEnteredWitness' = true,
          jointElectionWitness' = jointElectionWitness,
          newConfigCommittedWitness' = newConfigCommittedWitness,
          newClusterLeaderWitness' = newClusterLeaderWitness,
        },
      },
    }
  }

  // Once C_old,new is committed, leader appends C_new (§6)
  action appendNewConfig(leader: str): bool = {
    val n = nodes.get(leader)
    all {
      leader.in(ALL_NODES),
      n.role == "leader",
      n.config.inJoint,
      n.commitIndex >= n.lastConfigIndex,
      n.log.length() < MAX_LOG,
      val finalPayload: EntryPayload =
        Config({ oldMembers: n.config.newMembers, newMembers: n.config.newMembers, inJoint: false })
      val nextLog = n.log.append({ term: n.currentTerm, payload: finalPayload })
      val updated: MNode = {
        ...n,
        log: nextLog,
        config: configOfLog(leader, nextLog),
        lastConfigIndex: lastConfigIdxOfLog(nextLog),
        matchIndex: n.matchIndex.set(leader, nextLog.length()),
      }
      all {
        nodes' = nodes.set(leader, updated),
        leadersByTerm' = leadersByTerm,
        committedEntry' = committedEntry,
        commitConflict' = commitConflict,
        contractsOk' = contractsOk,
        jointEnteredWitness' = jointEnteredWitness,
        jointElectionWitness' = jointElectionWitness,
        newConfigCommittedWitness' = newConfigCommittedWitness,
        newClusterLeaderWitness' = newClusterLeaderWitness,
      },
    }
  }

  action clientRequest(leader: str): bool = {
    val n = nodes.get(leader)
    val nextLog = n.log.append({ term: n.currentTerm, payload: DATA_ENTRY_PAYLOAD })
    all {
      leader.in(ALL_NODES),
      n.role == "leader",
      n.log.length() < MAX_LOG,
      nodes' = nodes.set(leader, { ...n, log: nextLog, matchIndex: n.matchIndex.set(leader, nextLog.length()) }),
      leadersByTerm' = leadersByTerm,
      committedEntry' = committedEntry,
      commitConflict' = commitConflict,
      contractsOk' = contractsOk,
      jointEnteredWitness' = jointEnteredWitness,
      jointElectionWitness' = jointElectionWitness,
      newConfigCommittedWitness' = newConfigCommittedWitness,
      newClusterLeaderWitness' = newClusterLeaderWitness,
    }
  }

  action replicate(leader: str, target: str): bool = {
    val l = nodes.get(leader)
    val t = nodes.get(target)
    all {
      leader.in(ALL_NODES),
      target.in(ALL_NODES),
      leader != target,
      l.role == "leader",
      l.log.length() > 0,
      l.currentTerm >= t.currentTerm,
      val conflict = findFirstConflict(t.log, 0, l.log)
      val nextLog =
        if (conflict == l.log.length()) t.log
        else t.log.slice(0, conflict).concat(l.log.slice(conflict, l.log.length()))
      val oldC = if (t.commitIndex <= nextLog.length()) t.commitIndex else nextLog.length()
      val nextC = advanceFollowerCommit(oldC, l.commitIndex, nextLog.length())
      val tNext: MNode = {
        ...t,
        currentTerm: max2(t.currentTerm, l.currentTerm),
        votedFor: if (l.currentTerm > t.currentTerm) "" else t.votedFor,
        role: "follower",
        log: nextLog,
        commitIndex: nextC,
        config: configOfLog(target, nextLog),
        lastConfigIndex: lastConfigIdxOfLog(nextLog),
        matchIndex: ZERO_MATCH,
      }
      val lNext: MNode = {
        ...l,
        matchIndex: l.matchIndex.set(target, max2(l.matchIndex.get(target), l.log.length())),
      }
      val newConf = hasConflict(committedEntry, nextLog, oldC, nextC)
      all {
        nodes' = nodes.set(target, tNext).set(leader, lNext),
        leadersByTerm' = leadersByTerm,
        committedEntry' = recordEntries(committedEntry, nextLog, oldC, nextC),
        commitConflict' = (commitConflict or newConf),
        contractsOk' = contractsOk,
        jointEnteredWitness' = jointEnteredWitness,
        jointElectionWitness' = jointElectionWitness,
        newConfigCommittedWitness' = newConfigCommittedWitness,
        newClusterLeaderWitness' = newClusterLeaderWitness,
      },
    }
  }

  // Leader advances commitIndex via `computeJointCommitIndex_valid` using actual voter lists from `n.config`!
  action advanceCommit(leader: str): bool = {
    val n = nodes.get(leader)
    val oldM = matchListFor(n.matchIndex, n.config.oldMembers)
    val oldSz = n.config.oldMembers.length()
    val newM = if (n.config.inJoint) matchListFor(n.matchIndex, n.config.newMembers) else oldM
    val newSz = if (n.config.inJoint) n.config.newMembers.length() else oldSz
    val inJoint = n.config.inJoint
    all {
      leader.in(ALL_NODES),
      n.role == "leader",
      isValidVotingConfig(n.config),
      n.commitIndex < n.log.length(),
      val reqOk = computeJointCommitIndex_requires(n.log, oldM, oldSz, newM, newSz, inJoint, n.currentTerm, n.commitIndex)
      val validC = computeJointCommitIndex_valid(n.log, oldM, oldSz, newM, newSz, inJoint, n.currentTerm, n.commitIndex)
      all {
        validC.size() > 0,
        nondet nextC = validC.oneOf()
        val newConf = hasConflict(committedEntry, n.log, n.commitIndex, nextC)
        val committedCfg = nextC >= n.lastConfigIndex and n.lastConfigIndex > 0
        val committedNew = not(n.config.inJoint) and listToSet(n.config.oldMembers) == C_NEW and committedCfg
        // In Raft §6, a leader excluded from the committed configuration steps down.
        val nextRole = if (committedCfg and not(isVotingMember(leader, n.config))) "follower" else n.role
        all {
          nodes' = nodes.set(leader, { ...n, commitIndex: nextC, role: nextRole }),
          leadersByTerm' = leadersByTerm,
          committedEntry' = recordEntries(committedEntry, n.log, n.commitIndex, nextC),
          commitConflict' = (commitConflict or newConf),
          contractsOk' = (contractsOk and reqOk),
          jointEnteredWitness' = jointEnteredWitness,
          jointElectionWitness' = jointElectionWitness,
          newConfigCommittedWitness' = (newConfigCommittedWitness or committedNew),
          newClusterLeaderWitness' = newClusterLeaderWitness,
        },
      },
    }
  }

  // Candidate voter subsets: cover C_old majorities, C_new majorities, and C_old,new joint majorities
  pure val VOTER_SETS: Set[Set[str]] = Set(
    Set("s1", "s2"),
    Set("s1", "s3"),
    Set("s2", "s3"),
    Set("s3", "s4"),
    Set("s3", "s5"),
    Set("s4", "s5"),
    Set("s1", "s2", "s4", "s5"),
    Set("s1", "s3", "s4"),
    Set("s2", "s3", "s5"),
  )

  action step = any {
    {
      nondet voters = VOTER_SETS.oneOf()
      nondet cand = voters.oneOf()
      val hi = voters.fold(0, (acc, v) => max2(acc, nodes.get(v).currentTerm))
      val candTerms = Set(max2(1, hi), hi + 1).filter(t => t > nodes.get(cand).currentTerm and t >= 1 and t <= MAX_TERM)
      all {
        candTerms.size() > 0,
        nondet term = candTerms.oneOf()
        elect(cand, term, voters),
      }
    },
    all {
      val leaders = ALL_NODES.filter(id =>
        nodes.get(id).role == "leader" and
        not(nodes.get(id).config.inJoint) and
        listToSet(nodes.get(id).config.oldMembers) == C_OLD and
        nodes.get(id).log.length() < MAX_LOG
      )
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        startJointConfig(leader),
      },
    },
    all {
      val leaders = ALL_NODES.filter(id =>
        nodes.get(id).role == "leader" and
        nodes.get(id).config.inJoint and
        nodes.get(id).commitIndex >= nodes.get(id).lastConfigIndex and
        nodes.get(id).log.length() < MAX_LOG
      )
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        appendNewConfig(leader),
      },
    },
    all {
      val leaders = ALL_NODES.filter(id => nodes.get(id).role == "leader" and nodes.get(id).log.length() < MAX_LOG)
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        clientRequest(leader),
      },
    },
    all {
      val leaders = ALL_NODES.filter(id => nodes.get(id).role == "leader" and nodes.get(id).log.length() > 0)
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        nondet target = ALL_NODES.exclude(Set(leader)).oneOf()
        replicate(leader, target),
      },
    },
    all {
      val leaders = ALL_NODES.filter(id => nodes.get(id).role == "leader" and nodes.get(id).commitIndex < nodes.get(id).log.length())
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        advanceCommit(leader),
      },
    },
  }

  val ElectionSafetyInv =
    leadersByTerm.keys().forall(t => leadersByTerm.get(t).size() <= 1)

  val ConfigIntegrityInv =
    ALL_NODES.forall(s => {
      val n = nodes.get(s)
      n.config == configOfLog(s, n.log) and
      (n.config == EMPTY_CFG or isValidVotingConfig(n.config)) and
      (n.role == "leader" implies isValidVotingConfig(n.config))
    })

  val StateMachineSafetyInv =
    not(commitConflict) and
    ALL_NODES.forall(s => {
      val n = nodes.get(s)
      n.commitIndex <= n.log.length() and
      1.to(n.commitIndex).forall(idx =>
        idx.in(committedEntry.keys()) and n.log[idx - 1] == committedEntry.get(idx)
      )
    })

  val MembershipSafety =
    contractsOk and
    ConfigIntegrityInv and
    ElectionSafetyInv and
    StateMachineSafetyInv

  observation jointEnteredObs = jointEnteredWitness
  observation jointElectionObs = jointElectionWitness
  observation newConfigCommittedObs = newConfigCommittedWitness
  observation newClusterLeaderObs = newClusterLeaderWitness

  // Deterministic full reconfiguration C_old -> C_old,new -> C_new -> s4 elected leader!
  run jointConsensusReconfigurationTest = {
    init
      .then(elect("s1", 1, Set("s1", "s2")))
      .then(startJointConfig("s1"))
      .expect(nodes.get("s1").config.inJoint and nodes.get("s4").config == EMPTY_CFG and jointEnteredWitness)
      // Mid-reconfiguration election: s1 replicates C_old,new to s2, then s2 wins Term 2 joint quorum using joining s4, s5!
      .then(replicate("s1", "s2"))
      .then(elect("s2", 2, Set("s1", "s2", "s4", "s5")))
      .expect(nodes.get("s2").role == "leader" and jointElectionWitness)
      // Replicate C_old,new + commit via joint quorum, then append and commit C_new
      .then(replicate("s2", "s4"))
      .then(replicate("s2", "s5"))
      .then(clientRequest("s2"))
      .then(replicate("s2", "s1"))
      .then(replicate("s2", "s4"))
      .then(replicate("s2", "s5"))
      .then(advanceCommit("s2"))
      .expect(nodes.get("s2").commitIndex == 2)
      .then(appendNewConfig("s2"))
      .then(replicate("s2", "s4"))
      .then(replicate("s2", "s5"))
      .then(advanceCommit("s2"))
      .expect(
        nodes.get("s2").role == "follower" and
        listToSet(nodes.get("s2").config.oldMembers) == C_NEW and
        newConfigCommittedWitness
      )
      // s4 wins election in C_new with {s4, s5}!
      .then(elect("s4", 3, Set("s4", "s5")))
      .expect(nodes.get("s4").role == "leader" and newClusterLeaderWitness and MembershipSafety)
  }
}

// ═══════════════════════════════════════════════════════════════
// Raft §6 — 3-to-5 Membership Expansion (`raft_expansion`)
//
// Models expanding {s1, s2, s3} -> ({s1, s2, s3}, {s1, s2, s3, s4, s5}) -> {s1, s2, s3, s4, s5}.
// {s1, s2} (2/3 of C_old) and {s3, s4, s5} (3/5 of C_new) are completely disjoint:
// joining nodes `s4` and `s5` MUST start non-voting (`EMPTY_CFG`) so they cannot elect
// a second leader alongside {s1, s2} before `C_old,new` is entered. Every election and
// commit derives its voter sets directly from the replicated `Config` log payloads.
// ═══════════════════════════════════════════════════════════════
module raft_expansion {
  import raft_contracts.* from "../src/raft.contracts"

  pure val ALL_NODES: Set[str] = Set("s1", "s2", "s3", "s4", "s5")
  pure val C_OLD_LIST: List[str] = ["s1", "s2", "s3"]
  pure val C_OLD: Set[str] = Set("s1", "s2", "s3")
  pure val C_NEW_LIST: List[str] = ["s1", "s2", "s3", "s4", "s5"]
  pure val C_NEW: Set[str] = Set("s1", "s2", "s3", "s4", "s5")
  pure val MAX_TERM: int = 4
  pure val MAX_LOG: int = 4

  pure val INIT_CFG_OLD: ClusterConfig = {
    oldMembers: C_OLD_LIST,
    newMembers: C_OLD_LIST,
    inJoint: false,
  }
  pure val EMPTY_CFG: ClusterConfig = {
    oldMembers: [],
    newMembers: [],
    inJoint: false,
  }

  pure val JOINT_ENTRY_PAYLOAD: EntryPayload =
    Config({ oldMembers: C_OLD_LIST, newMembers: C_NEW_LIST, inJoint: true })
  pure val DATA_ENTRY_PAYLOAD: EntryPayload =
    Command({ command: "DATA" })

  type ENode = {
    currentTerm: int,
    votedFor: str,
    log: List[LogEntry],
    role: str,
    commitIndex: int,
    config: ClusterConfig,
    lastConfigIndex: int,
    matchIndex: str -> int,
  }

  pure val ZERO_MATCH: str -> int = ALL_NODES.mapBy(_ => 0)

  pure def initNodeFor(id: str): ENode = {
    currentTerm: 0,
    votedFor: "",
    log: [],
    role: "follower",
    commitIndex: 0,
    config: if (id.in(C_OLD)) INIT_CFG_OLD else EMPTY_CFG,
    lastConfigIndex: 0,
    matchIndex: ZERO_MATCH,
  }

  pure def max2(a: int, b: int): int = if (a > b) a else b

  pure def listToSet(xs: List[str]): Set[str] =
    xs.foldl(Set(), (acc, x) => acc.union(Set(x)))

  pure def configOfLog(id: str, log: List[LogEntry]): ClusterConfig = {
    val off = lastConfigOffsetInPrefix(log, log.length())
    if (off < 0) (if (id.in(C_OLD)) INIT_CFG_OLD else EMPTY_CFG)
    else {
      oldMembers: EntryPayload_oldMembers(log[off].payload),
      newMembers: EntryPayload_newMembers(log[off].payload),
      inJoint: EntryPayload_inJoint(log[off].payload),
    }
  }

  pure def lastConfigIdxOfLog(log: List[LogEntry]): int = {
    val off = lastConfigOffsetInPrefix(log, log.length())
    if (off < 0) 0 else off + 1
  }

  pure def isVotingMember(id: str, cfg: ClusterConfig): bool =
    isValidVotingConfig(cfg) and (
      id.in(listToSet(cfg.oldMembers)) or
      (cfg.inJoint and id.in(listToSet(cfg.newMembers)))
    )

  pure def matchListFor(m: str -> int, members: List[str]): List[int] =
    members.foldl([], (acc, id) => acc.append(m.get(id)))

  pure def votersSatisfyConfig(voters: Set[str], cfg: ClusterConfig): Set[bool] =
    if (not(isValidVotingConfig(cfg))) Set(false)
    else {
      val oldSet = listToSet(cfg.oldMembers)
      val newSet = listToSet(cfg.newMembers)
      val oldSz = cfg.oldMembers.length()
      val newSz = if (cfg.inJoint) cfg.newMembers.length() else oldSz
      val oldVotes = voters.intersect(oldSet).size()
      val newVotes = if (cfg.inJoint) voters.intersect(newSet).size() else oldVotes
      isJointQuorum_valid(oldVotes, oldSz, newVotes, newSz, cfg.inJoint)
    }

  pure def recordEntries(m: int -> LogEntry, log: List[LogEntry], oldC: int, newC: int): int -> LogEntry =
    (oldC + 1).to(newC).fold(m, (acc, idx) =>
      if (idx.in(acc.keys())) acc else acc.put(idx, log[idx - 1])
    )

  pure def hasConflict(m: int -> LogEntry, log: List[LogEntry], oldC: int, newC: int): bool =
    (oldC + 1).to(newC).exists(idx => idx.in(m.keys()) and m.get(idx) != log[idx - 1])

  var nodes: str -> ENode
  var leadersByTerm: int -> Set[str]
  var committedEntry: int -> LogEntry
  var commitConflict: bool
  var contractsOk: bool

  var jointEnteredWitness: bool
  var jointElectionWitness: bool
  var newConfigCommittedWitness: bool
  var expandedLeaderWitness: bool

  action init = all {
    nodes' = ALL_NODES.mapBy(id => initNodeFor(id)),
    leadersByTerm' = Map(),
    committedEntry' = Map(),
    commitConflict' = false,
    contractsOk' = true,
    jointEnteredWitness' = false,
    jointElectionWitness' = false,
    newConfigCommittedWitness' = false,
    expandedLeaderWitness' = false,
  }

  action elect(cand: str, term: int, voters: Set[str]): bool = {
    val c = nodes.get(cand)
    val cAllowed = isVotingMember(cand, c.config)
    val allGrant = voters.forall(v => {
      val vn = nodes.get(v)
      canGrantVote(vn.currentTerm, vn.votedFor, vn.log, term, cand, lastLogIndex(c.log), lastLogTerm(c.log))
    })
    val qValid = votersSatisfyConfig(voters, c.config)
    all {
      cand.in(ALL_NODES),
      cAllowed,
      cand.in(voters),
      term > c.currentTerm,
      term >= 1 and term <= MAX_TERM,
      allGrant,
      qValid.size() > 0,
      nondet isQ = qValid.oneOf()
      all {
        isQ,
        val updatedNodes = ALL_NODES.mapBy(id => {
          val n = nodes.get(id)
          if (id == cand) {
            ...n,
            currentTerm: max2(n.currentTerm, term),
            votedFor: cand,
            role: "leader",
            matchIndex: ZERO_MATCH.set(cand, n.log.length()),
          } else if (id.in(voters)) {
            ...n,
            currentTerm: max2(n.currentTerm, term),
            votedFor: cand,
            role: "follower",
            matchIndex: ZERO_MATCH,
          } else n
        })
        val prevL = if (term.in(leadersByTerm.keys())) leadersByTerm.get(term) else Set()
        val isExpandedLeader =
          not(c.config.inJoint) and
          listToSet(c.config.oldMembers) == C_NEW and
          cand.in(Set("s4", "s5"))
        all {
          nodes' = updatedNodes,
          leadersByTerm' = leadersByTerm.put(term, prevL.union(Set(cand))),
          committedEntry' = committedEntry,
          commitConflict' = commitConflict,
          contractsOk' = contractsOk,
          jointEnteredWitness' = jointEnteredWitness,
          jointElectionWitness' = (jointElectionWitness or c.config.inJoint),
          newConfigCommittedWitness' = newConfigCommittedWitness,
          expandedLeaderWitness' = (expandedLeaderWitness or isExpandedLeader),
        },
      },
    }
  }

  action startJointConfig(leader: str): bool = {
    val n = nodes.get(leader)
    val validStart = canStartConfigChange_valid(n.role == "leader", n.config.inJoint, n.commitIndex, n.lastConfigIndex)
    all {
      leader.in(ALL_NODES),
      n.role == "leader",
      not(n.config.inJoint),
      listToSet(n.config.oldMembers) == C_OLD,
      n.log.length() < MAX_LOG,
      validStart.size() > 0,
      nondet ok = validStart.oneOf()
      all {
        ok,
        val nextLog = n.log.append({ term: n.currentTerm, payload: JOINT_ENTRY_PAYLOAD })
        val updated: ENode = {
          ...n,
          log: nextLog,
          config: configOfLog(leader, nextLog),
          lastConfigIndex: lastConfigIdxOfLog(nextLog),
          matchIndex: n.matchIndex.set(leader, nextLog.length()),
        }
        all {
          nodes' = nodes.set(leader, updated),
          leadersByTerm' = leadersByTerm,
          committedEntry' = committedEntry,
          commitConflict' = commitConflict,
          contractsOk' = contractsOk,
          jointEnteredWitness' = true,
          jointElectionWitness' = jointElectionWitness,
          newConfigCommittedWitness' = newConfigCommittedWitness,
          expandedLeaderWitness' = expandedLeaderWitness,
        },
      },
    }
  }

  action appendNewConfig(leader: str): bool = {
    val n = nodes.get(leader)
    all {
      leader.in(ALL_NODES),
      n.role == "leader",
      n.config.inJoint,
      n.commitIndex >= n.lastConfigIndex,
      n.log.length() < MAX_LOG,
      val finalPayload: EntryPayload =
        Config({ oldMembers: n.config.newMembers, newMembers: n.config.newMembers, inJoint: false })
      val nextLog = n.log.append({ term: n.currentTerm, payload: finalPayload })
      val updated: ENode = {
        ...n,
        log: nextLog,
        config: configOfLog(leader, nextLog),
        lastConfigIndex: lastConfigIdxOfLog(nextLog),
        matchIndex: n.matchIndex.set(leader, nextLog.length()),
      }
      all {
        nodes' = nodes.set(leader, updated),
        leadersByTerm' = leadersByTerm,
        committedEntry' = committedEntry,
        commitConflict' = commitConflict,
        contractsOk' = contractsOk,
        jointEnteredWitness' = jointEnteredWitness,
        jointElectionWitness' = jointElectionWitness,
        newConfigCommittedWitness' = newConfigCommittedWitness,
        expandedLeaderWitness' = expandedLeaderWitness,
      },
    }
  }

  action clientRequest(leader: str): bool = {
    val n = nodes.get(leader)
    val nextLog = n.log.append({ term: n.currentTerm, payload: DATA_ENTRY_PAYLOAD })
    all {
      leader.in(ALL_NODES),
      n.role == "leader",
      n.log.length() < MAX_LOG,
      nodes' = nodes.set(leader, { ...n, log: nextLog, matchIndex: n.matchIndex.set(leader, nextLog.length()) }),
      leadersByTerm' = leadersByTerm,
      committedEntry' = committedEntry,
      commitConflict' = commitConflict,
      contractsOk' = contractsOk,
      jointEnteredWitness' = jointEnteredWitness,
      jointElectionWitness' = jointElectionWitness,
      newConfigCommittedWitness' = newConfigCommittedWitness,
      expandedLeaderWitness' = expandedLeaderWitness,
    }
  }

  action replicate(leader: str, target: str): bool = {
    val l = nodes.get(leader)
    val t = nodes.get(target)
    all {
      leader.in(ALL_NODES),
      target.in(ALL_NODES),
      leader != target,
      l.role == "leader",
      l.log.length() > 0,
      l.currentTerm >= t.currentTerm,
      val conflict = findFirstConflict(t.log, 0, l.log)
      val nextLog =
        if (conflict == l.log.length()) t.log
        else t.log.slice(0, conflict).concat(l.log.slice(conflict, l.log.length()))
      val oldC = if (t.commitIndex <= nextLog.length()) t.commitIndex else nextLog.length()
      val nextC = advanceFollowerCommit(oldC, l.commitIndex, nextLog.length())
      val tNext: ENode = {
        ...t,
        currentTerm: max2(t.currentTerm, l.currentTerm),
        votedFor: if (l.currentTerm > t.currentTerm) "" else t.votedFor,
        role: "follower",
        log: nextLog,
        commitIndex: nextC,
        config: configOfLog(target, nextLog),
        lastConfigIndex: lastConfigIdxOfLog(nextLog),
        matchIndex: ZERO_MATCH,
      }
      val lNext: ENode = {
        ...l,
        matchIndex: l.matchIndex.set(target, max2(l.matchIndex.get(target), l.log.length())),
      }
      val newConf = hasConflict(committedEntry, nextLog, oldC, nextC)
      all {
        nodes' = nodes.set(target, tNext).set(leader, lNext),
        leadersByTerm' = leadersByTerm,
        committedEntry' = recordEntries(committedEntry, nextLog, oldC, nextC),
        commitConflict' = (commitConflict or newConf),
        contractsOk' = contractsOk,
        jointEnteredWitness' = jointEnteredWitness,
        jointElectionWitness' = jointElectionWitness,
        newConfigCommittedWitness' = newConfigCommittedWitness,
        expandedLeaderWitness' = expandedLeaderWitness,
      },
    }
  }

  action advanceCommit(leader: str): bool = {
    val n = nodes.get(leader)
    val oldM = matchListFor(n.matchIndex, n.config.oldMembers)
    val oldSz = n.config.oldMembers.length()
    val newM = if (n.config.inJoint) matchListFor(n.matchIndex, n.config.newMembers) else oldM
    val newSz = if (n.config.inJoint) n.config.newMembers.length() else oldSz
    val inJoint = n.config.inJoint
    all {
      leader.in(ALL_NODES),
      n.role == "leader",
      isValidVotingConfig(n.config),
      n.commitIndex < n.log.length(),
      val reqOk = computeJointCommitIndex_requires(n.log, oldM, oldSz, newM, newSz, inJoint, n.currentTerm, n.commitIndex)
      val validC = computeJointCommitIndex_valid(n.log, oldM, oldSz, newM, newSz, inJoint, n.currentTerm, n.commitIndex)
      all {
        validC.size() > 0,
        nondet nextC = validC.oneOf()
        val newConf = hasConflict(committedEntry, n.log, n.commitIndex, nextC)
        val committedCfg = nextC >= n.lastConfigIndex and n.lastConfigIndex > 0
        val committedNew = not(n.config.inJoint) and listToSet(n.config.oldMembers) == C_NEW and committedCfg
        all {
          nodes' = nodes.set(leader, { ...n, commitIndex: nextC }),
          leadersByTerm' = leadersByTerm,
          committedEntry' = recordEntries(committedEntry, n.log, n.commitIndex, nextC),
          commitConflict' = (commitConflict or newConf),
          contractsOk' = (contractsOk and reqOk),
          jointEnteredWitness' = jointEnteredWitness,
          jointElectionWitness' = jointElectionWitness,
          newConfigCommittedWitness' = (newConfigCommittedWitness or committedNew),
          expandedLeaderWitness' = expandedLeaderWitness,
        },
      },
    }
  }

  // Includes both disjoint halves {s1,s2} (C_old) and {s3,s4,s5} (C_new), plus joint majorities!
  pure val VOTER_SETS: Set[Set[str]] = Set(
    Set("s1", "s2"),
    Set("s1", "s3"),
    Set("s2", "s3"),
    Set("s3", "s4", "s5"),
    Set("s1", "s4", "s5"),
    Set("s2", "s4", "s5"),
    Set("s1", "s2", "s3"),
    Set("s1", "s2", "s4"),
    Set("s1", "s3", "s5"),
    Set("s2", "s3", "s4"),
  )

  action step = any {
    {
      nondet voters = VOTER_SETS.oneOf()
      nondet cand = voters.oneOf()
      val hi = voters.fold(0, (acc, v) => max2(acc, nodes.get(v).currentTerm))
      val candTerms = Set(max2(1, hi), hi + 1).filter(t => t > nodes.get(cand).currentTerm and t >= 1 and t <= MAX_TERM)
      all {
        candTerms.size() > 0,
        nondet term = candTerms.oneOf()
        elect(cand, term, voters),
      }
    },
    all {
      val leaders = ALL_NODES.filter(id =>
        nodes.get(id).role == "leader" and
        not(nodes.get(id).config.inJoint) and
        listToSet(nodes.get(id).config.oldMembers) == C_OLD and
        nodes.get(id).log.length() < MAX_LOG
      )
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        startJointConfig(leader),
      },
    },
    all {
      val leaders = ALL_NODES.filter(id =>
        nodes.get(id).role == "leader" and
        nodes.get(id).config.inJoint and
        nodes.get(id).commitIndex >= nodes.get(id).lastConfigIndex and
        nodes.get(id).log.length() < MAX_LOG
      )
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        appendNewConfig(leader),
      },
    },
    all {
      val leaders = ALL_NODES.filter(id => nodes.get(id).role == "leader" and nodes.get(id).log.length() < MAX_LOG)
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        clientRequest(leader),
      },
    },
    all {
      val leaders = ALL_NODES.filter(id => nodes.get(id).role == "leader" and nodes.get(id).log.length() > 0)
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        nondet target = ALL_NODES.exclude(Set(leader)).oneOf()
        replicate(leader, target),
      },
    },
    all {
      val leaders = ALL_NODES.filter(id => nodes.get(id).role == "leader" and nodes.get(id).commitIndex < nodes.get(id).log.length())
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        advanceCommit(leader),
      },
    },
  }

  val ElectionSafetyInv =
    leadersByTerm.keys().forall(t => leadersByTerm.get(t).size() <= 1)

  val ConfigIntegrityInv =
    ALL_NODES.forall(s => {
      val n = nodes.get(s)
      n.config == configOfLog(s, n.log) and
      (n.config == EMPTY_CFG or isValidVotingConfig(n.config)) and
      (n.role == "leader" implies isValidVotingConfig(n.config))
    })

  val StateMachineSafetyInv =
    not(commitConflict) and
    ALL_NODES.forall(s => {
      val n = nodes.get(s)
      n.commitIndex <= n.log.length() and
      1.to(n.commitIndex).forall(idx =>
        idx.in(committedEntry.keys()) and n.log[idx - 1] == committedEntry.get(idx)
      )
    })

  val ExpansionSafety =
    contractsOk and
    ConfigIntegrityInv and
    ElectionSafetyInv and
    StateMachineSafetyInv

  observation jointEnteredObs = jointEnteredWitness
  observation jointElectionObs = jointElectionWitness
  observation newConfigCommittedObs = newConfigCommittedWitness
  observation expandedLeaderObs = expandedLeaderWitness

  // Deterministic 3-to-5 expansion with mid-expansion joint election and post-expansion {s3,s4,s5} election
  run expansionWithMidElectionTest = {
    init
      .then(elect("s1", 1, Set("s1", "s2")))
      .then(startJointConfig("s1"))
      .expect(nodes.get("s1").config.inJoint and nodes.get("s4").config == EMPTY_CFG and jointEnteredWitness)
      // Replicate C_old,new to s4; s4 (now in joint) wins Term 2 with joint quorum {s1, s2, s4} (2/3 of C_old & 3/5 of C_new)
      .then(replicate("s1", "s4"))
      .then(elect("s4", 2, Set("s1", "s2", "s4")))
      .expect(nodes.get("s4").role == "leader" and jointElectionWitness)
      // Commit C_old,new via Term-2 entry + joint quorum, then append and commit C_new = {s1..s5}
      .then(clientRequest("s4"))
      .then(replicate("s4", "s1"))
      .then(replicate("s4", "s2"))
      .then(advanceCommit("s4"))
      .expect(nodes.get("s4").commitIndex == 2)
      .then(appendNewConfig("s4"))
      .then(replicate("s4", "s3"))
      .then(replicate("s4", "s5"))
      .then(advanceCommit("s4"))
      .expect(
        nodes.get("s4").commitIndex == 3 and
        listToSet(nodes.get("s4").config.oldMembers) == C_NEW and
        newConfigCommittedWitness
      )
      // After C_new commits, s5 wins Term 3 with {s3, s4, s5} (3/5 of C_new)
      .then(elect("s5", 3, Set("s3", "s4", "s5")))
      .expect(nodes.get("s5").role == "leader" and expandedLeaderWitness and ExpansionSafety)
  }
}
