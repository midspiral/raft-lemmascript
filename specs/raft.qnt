// Raft — Multi-Node Adversarial Consensus Protocol (Raft Paper Section 5)
//
// Imports types, pure folds (`countReplicatedAt`), `*_requires`, `*_ensures`,
// and bounded nondeterministic `*_valid` contract oracles generated from
// `src/raft.ts` by `lemmascript-quint`.
//
// Models real distributed consensus hazards over an adversarial network:
//   - Arbitrary RPC delay, reordering, and duplication (Ongaro-style message sets)
//   - Split votes, concurrent elections, and stale leaders from older terms
//   - Reordered AppendEntries arriving after newer entries (must NOT truncate)
//   - Crash / restart wiping volatile state (`role`, `commitIndex`, `matchIndex`)
//     while preserving durable state (`currentTerm`, `votedFor`, `log`)
//   - Raft Figure 8 (§5.4.2): leader must NOT directly commit an entry from a
//     previous term even when replicated on a majority — deleting that single
//     conjunct in `src/raft.ts` lets `lemmascript-quint mutate` automatically
//     rediscover the Figure 8 safety violation!

module raft {
  import raft_contracts.* from "../src/raft.contracts"

  pure val NODES: List[str] = ["s1", "s2", "s3"]
  pure val NODE_SET: Set[str] = Set("s1", "s2", "s3")
  pure val CLUSTER_SIZE: int = 3
  pure val COMMANDS: Set[str] = Set("A", "B")
  pure val MAX_TERM: int = 6
  pure val MAX_LOG: int = 3

  type NodeState = {
    currentTerm: int,
    votedFor: str,
    log: List[LogEntry],
    role: str,
    commitIndex: int,
    votesGranted: Set[str],
    matchIndex: str -> int,
  }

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
  }

  pure val ZERO_MATCH: str -> int = NODE_SET.mapBy(_ => 0)

  pure val INITIAL_NODE: NodeState = {
    currentTerm: 0,
    votedFor: "",
    log: [],
    role: "follower",
    commitIndex: 0,
    votesGranted: Set(),
    matchIndex: ZERO_MATCH,
  }

  pure def max2(a: int, b: int): int = if (a > b) a else b

  pure def matchIndexList(m: str -> int): List[int] =
    NODES.foldl([], (acc, id) => acc.append(m.get(id)))

  pure def applyMerge(log: List[LogEntry], prevLogIdx: int, entries: List[LogEntry], conflict: int): List[LogEntry] =
    if (conflict == entries.length()) log
    else log.slice(0, prevLogIdx + conflict).concat(entries.slice(conflict, entries.length()))

  // Record all newly committed indices in (oldCommit + 1 .. newCommit) into committed maps.
  pure def recordCommittedEntries(
    entriesMap: int -> LogEntry,
    log: List[LogEntry],
    oldCommit: int,
    newCommit: int,
  ): int -> LogEntry =
    (oldCommit + 1).to(newCommit).fold(entriesMap, (acc, idx) =>
      if (idx.in(acc.keys())) acc else acc.put(idx, log[idx - 1])
    )

  pure def recordCommittedTerms(
    termsMap: int -> int,
    commitTerm: int,
    oldCommit: int,
    newCommit: int,
  ): int -> int =
    (oldCommit + 1).to(newCommit).fold(termsMap, (acc, idx) =>
      if (idx.in(acc.keys())) acc else acc.put(idx, commitTerm)
    )

  pure def hasCommitConflict(
    entriesMap: int -> LogEntry,
    log: List[LogEntry],
    oldCommit: int,
    newCommit: int,
  ): bool =
    (oldCommit + 1).to(newCommit).exists(idx =>
      idx.in(entriesMap.keys()) and entriesMap.get(idx) != log[idx - 1]
    )

  pure def hasFigure8Situation(n: NodeState): bool = {
    val mList = matchIndexList(n.matchIndex)
    n.role == "leader" and
    (n.commitIndex + 1).to(n.log.length()).exists(idx =>
      n.log[idx - 1].term < n.currentTerm and
      isQuorum(countReplicatedAt(mList, idx), CLUSTER_SIZE)
    )
  }

  // ── Protocol State ───────────────────────────────────────────

  var nodes: str -> NodeState
  var rvReqs: Set[RVReq]
  var rvResps: Set[RVResp]
  var aeReqs: Set[AEReq]
  var aeResps: Set[AEResp]

  // Ghost history for Raft Figure 3 safety properties
  var leadersByTerm: int -> Set[str]
  var committedEntry: int -> LogEntry
  var committedTerm: int -> int
  var commitConflict: bool
  var contractsOk: bool

  // Boolean non-vacuity witnesses (finite-state friendly for TLC)
  var electedLeaderWitness: bool
  var committedEntryWitness: bool
  var conflictOverwriteWitness: bool
  var staleLeaderRejectedWitness: bool
  var reorderedAppendWitness: bool
  var figure8GuardedWitness: bool

  action init = all {
    nodes' = NODE_SET.mapBy(_ => INITIAL_NODE),
    rvReqs' = Set(),
    rvResps' = Set(),
    aeReqs' = Set(),
    aeResps' = Set(),
    leadersByTerm' = Map(),
    committedEntry' = Map(),
    committedTerm' = Map(),
    commitConflict' = false,
    contractsOk' = true,
    electedLeaderWitness' = false,
    committedEntryWitness' = false,
    conflictOverwriteWitness' = false,
    staleLeaderRejectedWitness' = false,
    reorderedAppendWitness' = false,
    figure8GuardedWitness' = false,
  }

  // ── 1. Election timeout: node becomes candidate & broadcasts RequestVote ──
  action timeout(id: str): bool = {
    val n = nodes.get(id)
    val nextTerm = n.currentTerm + 1
    val updated: NodeState = {
      ...n,
      currentTerm: nextTerm,
      votedFor: id,
      role: "candidate",
      votesGranted: Set(id),
      matchIndex: ZERO_MATCH,
    }
    val newReqs = NODE_SET.exclude(Set(id)).map(peer => {
      term: nextTerm,
      from: id,
      to: peer,
      lastLogIdx: lastLogIndex(n.log),
      lastLogTerm: lastLogTerm(n.log),
    })
    all {
      id.in(NODE_SET),
      n.role != "leader",
      n.currentTerm < MAX_TERM,
      nodes' = nodes.set(id, updated),
      rvReqs' = rvReqs.union(newReqs),
      rvResps' = rvResps,
      aeReqs' = aeReqs,
      aeResps' = aeResps,
      leadersByTerm' = leadersByTerm,
      committedEntry' = committedEntry,
      committedTerm' = committedTerm,
      commitConflict' = commitConflict,
      contractsOk' = contractsOk,
      electedLeaderWitness' = electedLeaderWitness,
      committedEntryWitness' = committedEntryWitness,
      conflictOverwriteWitness' = conflictOverwriteWitness,
      staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
      reorderedAppendWitness' = reorderedAppendWitness,
      figure8GuardedWitness' = figure8GuardedWitness,
    }
  }

  // ── 2. Handle RequestVote RPC via LemmaScript's `canGrantVote_valid` oracle ──
  action deliverRequestVote(req: RVReq): bool = {
    val n = nodes.get(req.to)
    val reqOk = canGrantVote_requires(n.currentTerm, n.votedFor, n.log, req.term, req.from, req.lastLogIdx, req.lastLogTerm)
    val validGrant = canGrantVote_valid(n.currentTerm, n.votedFor, n.log, req.term, req.from, req.lastLogIdx, req.lastLogTerm)
    all {
      req.in(rvReqs),
      validGrant.size() > 0,
      nondet grant = validGrant.oneOf()
      val nextTerm = if (req.term > n.currentTerm) req.term else n.currentTerm
      val steppedDown = req.term > n.currentTerm
      val baseRole = if (steppedDown) "follower" else n.role
      val baseVoted = if (steppedDown) "" else n.votedFor
      val baseVotes = if (steppedDown) Set() else n.votesGranted
      val baseMatch = if (steppedDown) ZERO_MATCH else n.matchIndex
      val updated: NodeState =
        if (grant) {
          ...n,
          currentTerm: nextTerm,
          role: if (req.term >= n.currentTerm) "follower" else baseRole,
          votedFor: if (req.term >= n.currentTerm) req.from else baseVoted,
          votesGranted: if (req.term >= n.currentTerm) Set() else baseVotes,
          matchIndex: if (req.term >= n.currentTerm) ZERO_MATCH else baseMatch,
        } else {
          ...n,
          currentTerm: nextTerm,
          role: baseRole,
          votedFor: baseVoted,
          votesGranted: baseVotes,
          matchIndex: baseMatch,
        }
      val replyTerm = if (grant and req.term < n.currentTerm) req.term else nextTerm
      val resp: RVResp = {
        term: replyTerm,
        from: req.to,
        to: req.from,
        granted: grant,
      }
      all {
        nodes' = nodes.set(req.to, updated),
        rvReqs' = rvReqs.exclude(Set(req)),
        rvResps' = rvResps.union(Set(resp)),
        aeReqs' = aeReqs,
        aeResps' = aeResps,
        leadersByTerm' = leadersByTerm,
        committedEntry' = committedEntry,
        committedTerm' = committedTerm,
        commitConflict' = commitConflict,
        contractsOk' = (contractsOk and reqOk),
        electedLeaderWitness' = electedLeaderWitness,
        committedEntryWitness' = committedEntryWitness,
        conflictOverwriteWitness' = conflictOverwriteWitness,
        staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
        reorderedAppendWitness' = reorderedAppendWitness,
        figure8GuardedWitness' = figure8GuardedWitness,
      }
    }
  }

  // ── 3. Handle RequestVote response via LemmaScript's `isQuorum_valid` oracle ──
  action deliverVoteResponse(resp: RVResp): bool = {
    val n = nodes.get(resp.to)
    all {
      resp.in(rvResps),
      if (resp.term > n.currentTerm) {
        val stepped: NodeState = {
          ...n,
          currentTerm: resp.term,
          role: "follower",
          votedFor: "",
          votesGranted: Set(),
          matchIndex: ZERO_MATCH,
        }
        all {
          nodes' = nodes.set(resp.to, stepped),
          rvReqs' = rvReqs,
          rvResps' = rvResps.exclude(Set(resp)),
          aeReqs' = aeReqs,
          aeResps' = aeResps,
          leadersByTerm' = leadersByTerm,
          committedEntry' = committedEntry,
          committedTerm' = committedTerm,
          commitConflict' = commitConflict,
          contractsOk' = contractsOk,
          electedLeaderWitness' = electedLeaderWitness,
          committedEntryWitness' = committedEntryWitness,
          conflictOverwriteWitness' = conflictOverwriteWitness,
          staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
          reorderedAppendWitness' = reorderedAppendWitness,
          figure8GuardedWitness' = figure8GuardedWitness,
        }
      } else if (n.role == "candidate" and resp.term == n.currentTerm and resp.granted) {
        val nextVotes = n.votesGranted.union(Set(resp.from))
        val qReq = isQuorum_requires(nextVotes.size(), CLUSTER_SIZE)
        val validQ = isQuorum_valid(nextVotes.size(), CLUSTER_SIZE)
        all {
          validQ.size() > 0,
          nondet won = validQ.oneOf()
          val initMatch = ZERO_MATCH.set(resp.to, n.log.length())
          val updated: NodeState =
            if (won) { ...n, role: "leader", votesGranted: nextVotes, matchIndex: initMatch }
            else { ...n, votesGranted: nextVotes }
          val prevLeaders = if (n.currentTerm.in(leadersByTerm.keys())) leadersByTerm.get(n.currentTerm) else Set()
          val nextLeaders =
            if (won) leadersByTerm.put(n.currentTerm, prevLeaders.union(Set(resp.to)))
            else leadersByTerm
          all {
            nodes' = nodes.set(resp.to, updated),
            rvReqs' = rvReqs,
            rvResps' = rvResps.exclude(Set(resp)),
            aeReqs' = aeReqs,
            aeResps' = aeResps,
            leadersByTerm' = nextLeaders,
            committedEntry' = committedEntry,
            committedTerm' = committedTerm,
            commitConflict' = commitConflict,
            contractsOk' = (contractsOk and qReq),
            electedLeaderWitness' = (electedLeaderWitness or won),
            committedEntryWitness' = committedEntryWitness,
            conflictOverwriteWitness' = conflictOverwriteWitness,
            staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
            reorderedAppendWitness' = reorderedAppendWitness,
            figure8GuardedWitness' = figure8GuardedWitness,
          }
        }
      } else all {
        nodes' = nodes,
        rvReqs' = rvReqs,
        rvResps' = rvResps.exclude(Set(resp)),
        aeReqs' = aeReqs,
        aeResps' = aeResps,
        leadersByTerm' = leadersByTerm,
        committedEntry' = committedEntry,
        committedTerm' = committedTerm,
        commitConflict' = commitConflict,
        contractsOk' = contractsOk,
        electedLeaderWitness' = electedLeaderWitness,
        committedEntryWitness' = committedEntryWitness,
        conflictOverwriteWitness' = conflictOverwriteWitness,
        staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
        reorderedAppendWitness' = reorderedAppendWitness,
        figure8GuardedWitness' = figure8GuardedWitness,
      },
    }
  }

  // ── 4. Client submits command to current leader ──
  action clientRequest(leader: str, cmd: str): bool = {
    val n = nodes.get(leader)
    val nextLog = n.log.append({ term: n.currentTerm, payload: Command({ command: cmd }) })
    val updated: NodeState = {
      ...n,
      log: nextLog,
      matchIndex: n.matchIndex.set(leader, nextLog.length()),
    }
    all {
      leader.in(NODE_SET),
      n.role == "leader",
      n.log.length() < MAX_LOG,
      nodes' = nodes.set(leader, updated),
      rvReqs' = rvReqs,
      rvResps' = rvResps,
      aeReqs' = aeReqs,
      aeResps' = aeResps,
      leadersByTerm' = leadersByTerm,
      committedEntry' = committedEntry,
      committedTerm' = committedTerm,
      commitConflict' = commitConflict,
      contractsOk' = contractsOk,
      electedLeaderWitness' = electedLeaderWitness,
      committedEntryWitness' = committedEntryWitness,
      conflictOverwriteWitness' = conflictOverwriteWitness,
      staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
      reorderedAppendWitness' = reorderedAppendWitness,
      figure8GuardedWitness' = figure8GuardedWitness,
    }
  }

  // ── 5. Leader sends AppendEntries (heartbeat or log slice from prevIdx) ──
  action sendAppendEntries(leader: str, target: str, prevIdx: int): bool = {
    val n = nodes.get(leader)
    val req: AEReq = {
      term: n.currentTerm,
      from: leader,
      to: target,
      prevLogIdx: prevIdx,
      prevLogTerm: termAt(n.log, prevIdx),
      entries: n.log.slice(prevIdx, n.log.length()),
      leaderCommit: n.commitIndex,
    }
    all {
      leader.in(NODE_SET),
      target.in(NODE_SET),
      leader != target,
      n.role == "leader",
      0 <= prevIdx and prevIdx <= n.log.length(),
      prevIdx < n.log.length() or n.commitIndex > 0,
      not(req.in(aeReqs)),
      nodes' = nodes,
      rvReqs' = rvReqs,
      rvResps' = rvResps,
      aeReqs' = aeReqs.union(Set(req)),
      aeResps' = aeResps,
      leadersByTerm' = leadersByTerm,
      committedEntry' = committedEntry,
      committedTerm' = committedTerm,
      commitConflict' = commitConflict,
      contractsOk' = contractsOk,
      electedLeaderWitness' = electedLeaderWitness,
      committedEntryWitness' = committedEntryWitness,
      conflictOverwriteWitness' = conflictOverwriteWitness,
      staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
      reorderedAppendWitness' = reorderedAppendWitness,
      figure8GuardedWitness' = figure8GuardedWitness,
    }
  }

  // ── 6. Follower handles AppendEntries via `canAcceptAppend_valid`, `findFirstConflict_valid`, `mergeLog` ──
  action deliverAppendEntries(req: AEReq): bool = {
    val n = nodes.get(req.to)
    val accReq = canAcceptAppend_requires(n.currentTerm, req.term, n.log, req.prevLogIdx, req.prevLogTerm)
    val validAcc = canAcceptAppend_valid(n.currentTerm, req.term, n.log, req.prevLogIdx, req.prevLogTerm)
    all {
      req.in(aeReqs),
      validAcc.size() > 0,
      nondet accepted = validAcc.oneOf()
      if (accepted) {
        val inBounds = req.prevLogIdx <= n.log.length()
        if (not(inBounds)) {
          // Guard against OOB when `canAcceptAppend`'s prevLogMatches clause is mutated away
          all {
            nodes' = nodes,
            rvReqs' = rvReqs,
            rvResps' = rvResps,
            aeReqs' = aeReqs,
            aeResps' = aeResps,
            leadersByTerm' = leadersByTerm,
            committedEntry' = committedEntry,
            committedTerm' = committedTerm,
            commitConflict' = commitConflict,
            contractsOk' = false,
            electedLeaderWitness' = electedLeaderWitness,
            committedEntryWitness' = committedEntryWitness,
            conflictOverwriteWitness' = conflictOverwriteWitness,
            staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
            reorderedAppendWitness' = reorderedAppendWitness,
            figure8GuardedWitness' = figure8GuardedWitness,
          }
        } else {
          val conflictReq = findFirstConflict_requires(n.log, req.prevLogIdx, req.entries)
          val validConflict = findFirstConflict_valid(n.log, req.prevLogIdx, req.entries)
          all {
            validConflict.size() > 0,
            nondet conflict = validConflict.oneOf()
            val nextLog = applyMerge(n.log, req.prevLogIdx, req.entries, conflict)
            val mergeOk = mergeLog_requires(n.log, req.prevLogIdx, req.entries) and
                          mergeLog_ensures((_baseLog, _baseIdx, _incoming) => conflict, n.log, req.prevLogIdx, req.entries, nextLog)
            val oldCommitCapped = if (n.commitIndex <= nextLog.length()) n.commitIndex else nextLog.length()
            val advReq = advanceFollowerCommit_requires(oldCommitCapped, req.leaderCommit, nextLog.length())
            val nextCommit = advanceFollowerCommit(oldCommitCapped, req.leaderCommit, nextLog.length())
            val nextTerm = if (req.term > n.currentTerm) req.term else n.currentTerm
            val nextVoted = if (req.term > n.currentTerm) "" else n.votedFor
            val updated: NodeState = {
              ...n,
              currentTerm: nextTerm,
              votedFor: nextVoted,
              role: "follower",
              log: nextLog,
              commitIndex: nextCommit,
              votesGranted: Set(),
              matchIndex: ZERO_MATCH,
            }
            val resp: AEResp = {
              term: nextTerm,
              from: req.to,
              to: req.from,
              success: true,
              matchIdx: req.prevLogIdx + req.entries.length(),
            }
            val didOverwrite = conflict < req.entries.length() and (req.prevLogIdx + conflict) < n.log.length()
            val didKeepLonger = conflict == req.entries.length() and req.entries.length() > 0 and (req.prevLogIdx + req.entries.length()) < n.log.length()
            val newConflict = hasCommitConflict(committedEntry, nextLog, oldCommitCapped, nextCommit)
            val nextCommittedEntry = recordCommittedEntries(committedEntry, nextLog, oldCommitCapped, nextCommit)
            val nextCommittedTerm = recordCommittedTerms(committedTerm, nextTerm, oldCommitCapped, nextCommit)
            val staleAccepted = req.term < n.currentTerm
            all {
              updated != n or not(resp.in(aeResps)) or (didKeepLonger and not(reorderedAppendWitness)) or staleAccepted,
              nodes' = nodes.set(req.to, updated),
              rvReqs' = rvReqs,
              rvResps' = rvResps,
              aeReqs' = aeReqs,
              aeResps' = aeResps.union(Set(resp)),
              leadersByTerm' = leadersByTerm,
              committedEntry' = nextCommittedEntry,
              committedTerm' = nextCommittedTerm,
              commitConflict' = (commitConflict or newConflict or (n.commitIndex > nextLog.length())),
              contractsOk' = (contractsOk and accReq and conflictReq and mergeOk and advReq and not(staleAccepted)),
              electedLeaderWitness' = electedLeaderWitness,
              committedEntryWitness' = (committedEntryWitness or nextCommit > 0),
              conflictOverwriteWitness' = (conflictOverwriteWitness or didOverwrite),
              staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
              reorderedAppendWitness' = (reorderedAppendWitness or didKeepLonger),
              figure8GuardedWitness' = figure8GuardedWitness,
            }
          }
        }
      } else {
        val steppedDown = req.term > n.currentTerm
        val nextTerm = if (steppedDown) req.term else n.currentTerm
        val updated: NodeState =
          if (steppedDown) {
            ...n,
            currentTerm: req.term,
            votedFor: "",
            role: "follower",
            votesGranted: Set(),
            matchIndex: ZERO_MATCH,
          } else if (req.term == n.currentTerm and n.role == "candidate") {
            ...n,
            role: "follower",
            votesGranted: Set(),
          } else n
        val resp: AEResp = {
          term: nextTerm,
          from: req.to,
          to: req.from,
          success: false,
          matchIdx: 0,
        }
        val wasStale = req.term < n.currentTerm
        all {
          updated != n or not(resp.in(aeResps)),
          nodes' = nodes.set(req.to, updated),
          rvReqs' = rvReqs,
          rvResps' = rvResps,
          aeReqs' = aeReqs,
          aeResps' = aeResps.union(Set(resp)),
          leadersByTerm' = leadersByTerm,
          committedEntry' = committedEntry,
          committedTerm' = committedTerm,
          commitConflict' = commitConflict,
          contractsOk' = (contractsOk and accReq),
          electedLeaderWitness' = electedLeaderWitness,
          committedEntryWitness' = committedEntryWitness,
          conflictOverwriteWitness' = conflictOverwriteWitness,
          staleLeaderRejectedWitness' = (staleLeaderRejectedWitness or wasStale),
          reorderedAppendWitness' = reorderedAppendWitness,
          figure8GuardedWitness' = figure8GuardedWitness,
        }
      },
    }
  }

  // ── 7. Leader handles AppendEntries response (updates matchIndex monotonically) ──
  action deliverAppendResponse(resp: AEResp): bool = {
    val n = nodes.get(resp.to)
    all {
      resp.in(aeResps),
      if (resp.term > n.currentTerm) {
        val stepped: NodeState = {
          ...n,
          currentTerm: resp.term,
          role: "follower",
          votedFor: "",
          votesGranted: Set(),
          matchIndex: ZERO_MATCH,
        }
        all {
          nodes' = nodes.set(resp.to, stepped),
          rvReqs' = rvReqs,
          rvResps' = rvResps,
          aeReqs' = aeReqs,
          aeResps' = aeResps.exclude(Set(resp)),
          leadersByTerm' = leadersByTerm,
          committedEntry' = committedEntry,
          committedTerm' = committedTerm,
          commitConflict' = commitConflict,
          contractsOk' = contractsOk,
          electedLeaderWitness' = electedLeaderWitness,
          committedEntryWitness' = committedEntryWitness,
          conflictOverwriteWitness' = conflictOverwriteWitness,
          staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
          reorderedAppendWitness' = reorderedAppendWitness,
          figure8GuardedWitness' = figure8GuardedWitness,
        }
      } else if (n.role == "leader" and resp.term == n.currentTerm and resp.success) {
        val curMatch = n.matchIndex.get(resp.from)
        val nextMatchVal = max2(curMatch, resp.matchIdx)
        val updated: NodeState = {
          ...n,
          matchIndex: n.matchIndex.set(resp.from, nextMatchVal),
        }
        all {
          nodes' = nodes.set(resp.to, updated),
          rvReqs' = rvReqs,
          rvResps' = rvResps,
          aeReqs' = aeReqs,
          aeResps' = aeResps.exclude(Set(resp)),
          leadersByTerm' = leadersByTerm,
          committedEntry' = committedEntry,
          committedTerm' = committedTerm,
          commitConflict' = commitConflict,
          contractsOk' = contractsOk,
          electedLeaderWitness' = electedLeaderWitness,
          committedEntryWitness' = committedEntryWitness,
          conflictOverwriteWitness' = conflictOverwriteWitness,
          staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
          reorderedAppendWitness' = reorderedAppendWitness,
          figure8GuardedWitness' = (figure8GuardedWitness or hasFigure8Situation(updated)),
        }
      } else all {
        nodes' = nodes,
        rvReqs' = rvReqs,
        rvResps' = rvResps,
        aeReqs' = aeReqs,
        aeResps' = aeResps.exclude(Set(resp)),
        leadersByTerm' = leadersByTerm,
        committedEntry' = committedEntry,
        committedTerm' = committedTerm,
        commitConflict' = commitConflict,
        contractsOk' = contractsOk,
        electedLeaderWitness' = electedLeaderWitness,
        committedEntryWitness' = committedEntryWitness,
        conflictOverwriteWitness' = conflictOverwriteWitness,
        staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
        reorderedAppendWitness' = reorderedAppendWitness,
        figure8GuardedWitness' = figure8GuardedWitness,
      },
    }
  }

  // ── 8. Leader advances commitIndex via `computeCommitIndex_valid` (Raft Figure 8 rule!) ──
  action advanceCommit(leader: str): bool = {
    val n = nodes.get(leader)
    val mList = matchIndexList(n.matchIndex)
    val cReq = computeCommitIndex_requires(n.log, mList, CLUSTER_SIZE, n.currentTerm, n.commitIndex)
    val validCommit = computeCommitIndex_valid(n.log, mList, CLUSTER_SIZE, n.currentTerm, n.commitIndex)
    all {
      leader.in(NODE_SET),
      n.role == "leader",
      n.commitIndex < n.log.length(),
      validCommit.size() > 0,
      nondet nextCommit = validCommit.oneOf()
      val updated: NodeState = { ...n, commitIndex: nextCommit }
      val newConflict = hasCommitConflict(committedEntry, n.log, n.commitIndex, nextCommit)
      val nextCommittedEntry = recordCommittedEntries(committedEntry, n.log, n.commitIndex, nextCommit)
      val nextCommittedTerm = recordCommittedTerms(committedTerm, n.currentTerm, n.commitIndex, nextCommit)
      val guardedFig8 = hasFigure8Situation(updated) and nextCommit == n.commitIndex
      all {
        nodes' = nodes.set(leader, updated),
        rvReqs' = rvReqs,
        rvResps' = rvResps,
        aeReqs' = aeReqs,
        aeResps' = aeResps,
        leadersByTerm' = leadersByTerm,
        committedEntry' = nextCommittedEntry,
        committedTerm' = nextCommittedTerm,
        commitConflict' = (commitConflict or newConflict),
        contractsOk' = (contractsOk and cReq),
        electedLeaderWitness' = electedLeaderWitness,
        committedEntryWitness' = (committedEntryWitness or nextCommit > 0),
        conflictOverwriteWitness' = conflictOverwriteWitness,
        staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
        reorderedAppendWitness' = reorderedAppendWitness,
        figure8GuardedWitness' = (figure8GuardedWitness or guardedFig8),
      }
    }
  }

  // ── 9. Node crash & restart (wipes volatile state, keeps durable currentTerm/votedFor/log) ──
  action restart(id: str): bool = {
    val n = nodes.get(id)
    val restarted: NodeState = {
      currentTerm: n.currentTerm,
      votedFor: n.votedFor,
      log: n.log,
      role: "follower",
      commitIndex: 0,
      votesGranted: Set(),
      matchIndex: ZERO_MATCH,
    }
    all {
      id.in(NODE_SET),
      n.role == "leader" or n.commitIndex > 0,
      nodes' = nodes.set(id, restarted),
      rvReqs' = rvReqs,
      rvResps' = rvResps,
      aeReqs' = aeReqs,
      aeResps' = aeResps,
      leadersByTerm' = leadersByTerm,
      committedEntry' = committedEntry,
      committedTerm' = committedTerm,
      commitConflict' = commitConflict,
      contractsOk' = contractsOk,
      electedLeaderWitness' = electedLeaderWitness,
      committedEntryWitness' = committedEntryWitness,
      conflictOverwriteWitness' = conflictOverwriteWitness,
      staleLeaderRejectedWitness' = staleLeaderRejectedWitness,
      reorderedAppendWitness' = reorderedAppendWitness,
      figure8GuardedWitness' = figure8GuardedWitness,
    }
  }

  action step = any {
    all {
      val nonLeaders = NODE_SET.filter(id => nodes.get(id).role != "leader" and nodes.get(id).currentTerm < MAX_TERM)
      all {
        nonLeaders.size() > 0,
        nondet id = nonLeaders.oneOf()
        timeout(id),
      },
    },
    all {
      rvReqs.size() > 0,
      nondet req = rvReqs.oneOf()
      deliverRequestVote(req),
    },
    all {
      rvResps.size() > 0,
      nondet resp = rvResps.oneOf()
      deliverVoteResponse(resp),
    },
    all {
      val appendable = NODE_SET.filter(id => nodes.get(id).role == "leader" and nodes.get(id).log.length() < MAX_LOG)
      all {
        appendable.size() > 0,
        nondet id = appendable.oneOf()
        nondet cmd = COMMANDS.oneOf()
        clientRequest(id, cmd),
      },
    },
    all {
      val leaders = NODE_SET.filter(id => nodes.get(id).role == "leader" and (nodes.get(id).log.length() > 0 or nodes.get(id).commitIndex > 0))
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        nondet target = NODE_SET.exclude(Set(leader)).oneOf()
        val n = nodes.get(leader)
        val maxPrev = if (n.commitIndex > 0) n.log.length() else n.log.length() - 1
        nondet prevIdx = 0.to(maxPrev).oneOf()
        sendAppendEntries(leader, target, prevIdx),
      },
    },
    all {
      aeReqs.size() > 0,
      nondet req = aeReqs.oneOf()
      deliverAppendEntries(req),
    },
    all {
      aeResps.size() > 0,
      nondet resp = aeResps.oneOf()
      deliverAppendResponse(resp),
    },
    all {
      val committable = NODE_SET.filter(id => nodes.get(id).role == "leader" and nodes.get(id).commitIndex < nodes.get(id).log.length())
      all {
        committable.size() > 0,
        nondet id = committable.oneOf()
        advanceCommit(id),
      },
    },
    all {
      val restartable = NODE_SET.filter(id => nodes.get(id).role == "leader" or nodes.get(id).commitIndex > 0)
      all {
        restartable.size() > 0,
        nondet id = restartable.oneOf()
        restart(id),
      },
    },
  }

  // ── Raft Figure 3 Safety Invariants ──────────────────────────

  // 1. Election Safety: at most one leader can be elected in any given term.
  val ElectionSafetyInv =
    leadersByTerm.keys().forall(t => leadersByTerm.get(t).size() <= 1)

  // 2. Log Matching: if two logs contain an entry with the same index and term,
  //    then the logs are identical in all entries up through that index (and terms are monotonic).
  val LogMatchingInv =
    NODE_SET.forall(s => isTermMonotonic(nodes.get(s).log)) and
    NODE_SET.forall(s1 =>
      NODE_SET.forall(s2 => {
        val l1 = nodes.get(s1).log
        val l2 = nodes.get(s2).log
        val minLen = if (l1.length() < l2.length()) l1.length() else l2.length()
        0.to(minLen - 1).forall(i =>
          (l1[i].term == l2[i].term) implies logsAgreeUpTo(l1, l2, i + 1)
        )
      })
    )

  // 3. Leader Completeness: if a log entry is committed in term T, it is present
  //    in the logs of all leaders for terms >= T.
  val LeaderCompletenessInv =
    NODE_SET.forall(s => {
      val n = nodes.get(s)
      n.role == "leader" implies
        committedEntry.keys().forall(idx =>
          (n.currentTerm >= committedTerm.get(idx)) implies
            (idx <= n.log.length() and n.log[idx - 1] == committedEntry.get(idx))
        )
    })

  // 4. State Machine Safety: no two servers ever commit different entries at the same index.
  val StateMachineSafetyInv =
    not(commitConflict) and
    NODE_SET.forall(s => {
      val n = nodes.get(s)
      n.commitIndex <= n.log.length() and
      1.to(n.commitIndex).forall(idx =>
        idx.in(committedEntry.keys()) and n.log[idx - 1] == committedEntry.get(idx)
      )
    })

  val RaftSafety =
    contractsOk and
    ElectionSafetyInv and
    LogMatchingInv and
    LeaderCompletenessInv and
    StateMachineSafetyInv

  // Non-vacuity observations (reported by `quint run --verbosity=2`)
  observation electedLeaderObs = electedLeaderWitness
  observation committedEntryObs = committedEntryWitness
  observation conflictOverwriteObs = conflictOverwriteWitness
  observation staleLeaderRejectedObs = staleLeaderRejectedWitness
  observation reorderedAppendObs = reorderedAppendWitness
  observation figure8GuardedObs = figure8GuardedWitness

  // ── Executable Protocol Scenarios (`quint test`) ─────────────

  // Scenario 1: Normal election, replication, commit, and follower catch-up
  run normalElectionAndCommitTest = {
    init
      .then(timeout("s1"))
      .then(deliverRequestVote({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 }))
      .then(deliverVoteResponse({ term: 1, from: "s2", to: "s1", granted: true }))
      .expect(nodes.get("s1").role == "leader" and electedLeaderWitness)
      .then(clientRequest("s1", "A"))
      .then(sendAppendEntries("s1", "s2", 0))
      .then(deliverAppendEntries({ term: 1, from: "s1", to: "s2", prevLogIdx: 0, prevLogTerm: 0, entries: [{ term: 1, payload: Command({ command: "A" }) }], leaderCommit: 0 }))
      .then(deliverAppendResponse({ term: 1, from: "s2", to: "s1", success: true, matchIdx: 1 }))
      .then(advanceCommit("s1"))
      .expect(nodes.get("s1").commitIndex == 1 and committedEntry.get(1) == { term: 1, payload: Command({ command: "A" }) })
      .then(sendAppendEntries("s1", "s2", 1))
      .then(deliverAppendEntries({ term: 1, from: "s1", to: "s2", prevLogIdx: 1, prevLogTerm: 1, entries: [], leaderCommit: 1 }))
      .expect(nodes.get("s2").commitIndex == 1 and RaftSafety)
  }

  // Scenario 2: THE RAFT FIGURE 8 SCENARIO (§5.4.2)
  //   - Term 1: s1 wins, appends (1, "A") locally only.
  //   - Term 2: s3 wins from {s3, s2}, appends (2, "B") locally only.
  //   - Term 3: s1 wins from {s1, s2}, replicates old-term (1, "A") to s2 (majority!).
  //             s1 MUST NOT commit (1, "A") in term 3 (term 1 != 3)!
  //   - Term 4: s3 wins from {s3, s2} (lastLogTerm 2 > 1!), overwrites uncommitted (1, "A")
  //             with (2, "B"), appends (4, "A"), replicates both, and commits index 2 safely!
  //   Deleting `log[idx - 1].term === currentTerm` in `src/raft.ts` makes step 4 commit (1, "A")
  //   and step 5 IMMEDIATELY violate LeaderCompletenessInv + StateMachineSafetyInv!
  run figure8SafetyTest = {
    init
      // Term 1: s1 elected leader, appends (1, "A") locally
      .then(timeout("s1"))
      .then(deliverRequestVote({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 }))
      .then(deliverVoteResponse({ term: 1, from: "s2", to: "s1", granted: true }))
      .then(clientRequest("s1", "A"))
      // Term 2: s3 elected leader by {s3, s2}, appends (2, "B") locally
      .then(timeout("s3")) // term 1
      .then(timeout("s3")) // term 2
      .then(deliverRequestVote({ term: 2, from: "s3", to: "s2", lastLogIdx: 0, lastLogTerm: 0 }))
      .then(deliverVoteResponse({ term: 2, from: "s2", to: "s3", granted: true }))
      .then(clientRequest("s3", "B"))
      // Term 3: s1 steps down / restarts, wins term 3 with {s1, s2}
      .then(restart("s1"))
      .then(timeout("s1")) // term 2
      .then(timeout("s1")) // term 3
      .then(deliverRequestVote({ term: 3, from: "s1", to: "s2", lastLogIdx: 1, lastLogTerm: 1 }))
      .then(deliverVoteResponse({ term: 3, from: "s2", to: "s1", granted: true }))
      // s1 replicates old-term (1, "A") to s2 -> now on majority {s1, s2}!
      .then(sendAppendEntries("s1", "s2", 0))
      .then(deliverAppendEntries({ term: 3, from: "s1", to: "s2", prevLogIdx: 0, prevLogTerm: 0, entries: [{ term: 1, payload: Command({ command: "A" }) }], leaderCommit: 0 }))
      .then(deliverAppendResponse({ term: 3, from: "s2", to: "s1", success: true, matchIdx: 1 }))
      // Figure 8 guard: s1 attempts commit -> MUST stay at 0!
      .then(advanceCommit("s1"))
      .expect(nodes.get("s1").commitIndex == 0 and figure8GuardedWitness)
      // Term 4: s3 restarts, wins term 4 with {s3, s2} (2 > 1 beats s2's (1, "A")!)
      .then(restart("s3"))
      .then(timeout("s3")) // term 3
      .then(timeout("s3")) // term 4
      .then(deliverRequestVote({ term: 4, from: "s3", to: "s2", lastLogIdx: 1, lastLogTerm: 2 }))
      .then(deliverVoteResponse({ term: 4, from: "s2", to: "s3", granted: true }))
      .expect(nodes.get("s3").role == "leader" and RaftSafety)
      // s3 appends (4, "A"), overwrites s2's uncommitted (1, "A"), commits index 2 safely
      .then(clientRequest("s3", "A"))
      .then(sendAppendEntries("s3", "s2", 0))
      .then(deliverAppendEntries({ term: 4, from: "s3", to: "s2", prevLogIdx: 0, prevLogTerm: 0, entries: [{ term: 2, payload: Command({ command: "B" }) }, { term: 4, payload: Command({ command: "A" }) }], leaderCommit: 0 }))
      .then(deliverAppendResponse({ term: 4, from: "s2", to: "s3", success: true, matchIdx: 2 }))
      .then(advanceCommit("s3"))
      .expect(nodes.get("s3").commitIndex == 2 and conflictOverwriteWitness and RaftSafety)
  }

  // Scenario 3: Reordered stale AppendEntries RPC must NOT truncate already-matching suffix (§5.3)
  run reorderedAppendNoTruncationTest = {
    init
      .then(timeout("s1"))
      .then(deliverRequestVote({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 }))
      .then(deliverVoteResponse({ term: 1, from: "s2", to: "s1", granted: true }))
      .then(clientRequest("s1", "A"))
      .then(sendAppendEntries("s1", "s2", 0)) // old RPC with 1 entry stays in network
      .then(clientRequest("s1", "B"))
      .then(sendAppendEntries("s1", "s2", 0)) // newer RPC with 2 entries arrives first!
      .then(deliverAppendEntries({ term: 1, from: "s1", to: "s2", prevLogIdx: 0, prevLogTerm: 0, entries: [{ term: 1, payload: Command({ command: "A" }) }, { term: 1, payload: Command({ command: "B" }) }], leaderCommit: 0 }))
      .expect(nodes.get("s2").log.length() == 2)
      // Now the OLDER 1-entry RPC arrives out of order -> MUST keep both entries!
      .then(deliverAppendEntries({ term: 1, from: "s1", to: "s2", prevLogIdx: 0, prevLogTerm: 0, entries: [{ term: 1, payload: Command({ command: "A" }) }], leaderCommit: 0 }))
      .expect(nodes.get("s2").log.length() == 2 and reorderedAppendWitness and RaftSafety)
  }
}

// ═══════════════════════════════════════════════════════════════
// Level 0 — Quorum-Step Abstract Raft (`raft_abstract`)
//
// Same LemmaScript-generated `raft_contracts` oracles (`canGrantVote_valid`,
// `isQuorum_valid`, `canAcceptAppend_valid`, `findFirstConflict_valid`,
// `mergeLog_ensures`, `computeCommitIndex_valid`), abstracting election &
// replication handshakes into atomic steps so deep multi-term failure
// scenarios like Raft Figure 8 (§5.4.2) sit at depth 8 instead of depth 24.
// ═══════════════════════════════════════════════════════════════
module raft_abstract {
  import raft_contracts.* from "../src/raft.contracts"

  pure val NODES: List[str] = ["s1", "s2", "s3"]
  pure val NODE_SET: Set[str] = Set("s1", "s2", "s3")
  pure val CLUSTER_SIZE: int = 3
  pure val COMMANDS: Set[str] = Set("A", "B")
  pure val MAX_TERM: int = 5
  pure val MAX_LOG: int = 3

  type ANode = {
    currentTerm: int,
    votedFor: str,
    log: List[LogEntry],
    role: str,
    commitIndex: int,
    matchIndex: str -> int,
  }

  pure val ZERO_MATCH: str -> int = NODE_SET.mapBy(_ => 0)

  pure val INIT_NODE: ANode = {
    currentTerm: 0,
    votedFor: "",
    log: [],
    role: "follower",
    commitIndex: 0,
    matchIndex: ZERO_MATCH,
  }

  pure def max2(a: int, b: int): int = if (a > b) a else b

  pure def matchList(m: str -> int): List[int] =
    NODES.foldl([], (acc, id) => acc.append(m.get(id)))

  pure def applyMerge(log: List[LogEntry], prevLogIdx: int, entries: List[LogEntry], conflict: int): List[LogEntry] =
    if (conflict == entries.length()) log
    else log.slice(0, prevLogIdx + conflict).concat(entries.slice(conflict, entries.length()))

  pure def recordEntries(m: int -> LogEntry, log: List[LogEntry], oldC: int, newC: int): int -> LogEntry =
    (oldC + 1).to(newC).fold(m, (acc, idx) =>
      if (idx.in(acc.keys())) acc else acc.put(idx, log[idx - 1])
    )

  pure def recordTerms(m: int -> int, t: int, oldC: int, newC: int): int -> int =
    (oldC + 1).to(newC).fold(m, (acc, idx) =>
      if (idx.in(acc.keys())) acc else acc.put(idx, t)
    )

  pure def hasConflict(m: int -> LogEntry, log: List[LogEntry], oldC: int, newC: int): bool =
    (oldC + 1).to(newC).exists(idx => idx.in(m.keys()) and m.get(idx) != log[idx - 1])

  var nodes: str -> ANode
  var leadersByTerm: int -> Set[str]
  var committedEntry: int -> LogEntry
  var committedTerm: int -> int
  var commitConflict: bool
  var contractsOk: bool
  var figure8GuardedWitness: bool

  action init = all {
    nodes' = NODE_SET.mapBy(_ => INIT_NODE),
    leadersByTerm' = Map(),
    committedEntry' = Map(),
    committedTerm' = Map(),
    commitConflict' = false,
    contractsOk' = true,
    figure8GuardedWitness' = false,
  }

  // Atomic election in `term` where `cand` requests votes from `voters` (using `canGrantVote_valid` + `isQuorum_valid`).
  action elect(cand: str, term: int, peer: str): bool = {
    val c = nodes.get(cand)
    val p = nodes.get(peer)
    val cReqOk = canGrantVote_requires(c.currentTerm, c.votedFor, c.log, term, cand, lastLogIndex(c.log), lastLogTerm(c.log))
    val pReqOk = canGrantVote_requires(p.currentTerm, p.votedFor, p.log, term, cand, lastLogIndex(c.log), lastLogTerm(c.log))
    val validSelf = canGrantVote_valid(c.currentTerm, c.votedFor, c.log, term, cand, lastLogIndex(c.log), lastLogTerm(c.log))
    val validPeer = canGrantVote_valid(p.currentTerm, p.votedFor, p.log, term, cand, lastLogIndex(c.log), lastLogTerm(c.log))
    val qValid = isQuorum_valid(2, CLUSTER_SIZE)
    all {
      cand.in(NODE_SET),
      peer.in(NODE_SET),
      cand != peer,
      term >= 1 and term <= MAX_TERM,
      validSelf.size() > 0,
      validPeer.size() > 0,
      qValid.size() > 0,
      nondet selfGrant = validSelf.oneOf()
      nondet peerGrant = validPeer.oneOf()
      nondet isQ = qValid.oneOf()
      all {
        selfGrant,
        peerGrant,
        isQ,
        val cNext: ANode = {
          ...c,
          currentTerm: max2(c.currentTerm, term),
          votedFor: cand,
          role: "leader",
          matchIndex: ZERO_MATCH.set(cand, c.log.length()),
        }
        val pNext: ANode = {
          ...p,
          currentTerm: max2(p.currentTerm, term),
          votedFor: cand,
          role: "follower",
          matchIndex: ZERO_MATCH,
        }
        val prevLeaders = if (term.in(leadersByTerm.keys())) leadersByTerm.get(term) else Set()
        all {
          nodes' = nodes.set(cand, cNext).set(peer, pNext),
          leadersByTerm' = leadersByTerm.put(term, prevLeaders.union(Set(cand))),
          committedEntry' = committedEntry,
          committedTerm' = committedTerm,
          commitConflict' = commitConflict,
          contractsOk' = (contractsOk and cReqOk and pReqOk and term >= c.currentTerm and term >= p.currentTerm),
          figure8GuardedWitness' = figure8GuardedWitness,
        },
      },
    }
  }

  action clientRequest(leader: str, cmd: str): bool = {
    val n = nodes.get(leader)
    val nextLog = n.log.append({ term: n.currentTerm, payload: Command({ command: cmd }) })
    all {
      leader.in(NODE_SET),
      n.role == "leader",
      n.log.length() < MAX_LOG,
      nodes' = nodes.set(leader, { ...n, log: nextLog, matchIndex: n.matchIndex.set(leader, nextLog.length()) }),
      leadersByTerm' = leadersByTerm,
      committedEntry' = committedEntry,
      committedTerm' = committedTerm,
      commitConflict' = commitConflict,
      contractsOk' = contractsOk,
      figure8GuardedWitness' = figure8GuardedWitness,
    }
  }

  // Atomic replication from `leader` to `target` starting at `prevIdx` (can be stale leader!).
  action replicate(leader: str, target: str, prevIdx: int): bool = {
    val l = nodes.get(leader)
    val t = nodes.get(target)
    val entries = l.log.slice(prevIdx, l.log.length())
    val prevTerm = termAt(l.log, prevIdx)
    val accReq = canAcceptAppend_requires(t.currentTerm, l.currentTerm, t.log, prevIdx, prevTerm)
    val validAcc = canAcceptAppend_valid(t.currentTerm, l.currentTerm, t.log, prevIdx, prevTerm)
    all {
      leader.in(NODE_SET),
      target.in(NODE_SET),
      leader != target,
      l.role == "leader",
      0 <= prevIdx and prevIdx <= l.log.length(),
      validAcc.size() > 0,
      nondet accepted = validAcc.oneOf()
      if (accepted) {
        if (prevIdx > t.log.length()) {
          all {
            nodes' = nodes,
            leadersByTerm' = leadersByTerm,
            committedEntry' = committedEntry,
            committedTerm' = committedTerm,
            commitConflict' = commitConflict,
            contractsOk' = false,
            figure8GuardedWitness' = figure8GuardedWitness,
          }
        } else {
          val validConflict = findFirstConflict_valid(t.log, prevIdx, entries)
          all {
            validConflict.size() > 0,
            nondet conflict = validConflict.oneOf()
            if (prevIdx + conflict > t.log.length()) {
              all {
                nodes' = nodes,
                leadersByTerm' = leadersByTerm,
                committedEntry' = committedEntry,
                committedTerm' = committedTerm,
                commitConflict' = commitConflict,
                contractsOk' = false,
                figure8GuardedWitness' = figure8GuardedWitness,
              }
            } else {
              val nextLog = applyMerge(t.log, prevIdx, entries, conflict)
              val mergeOk = mergeLog_requires(t.log, prevIdx, entries) and
                            mergeLog_ensures((_baseLog, _baseIdx, _incoming) => conflict, t.log, prevIdx, entries, nextLog)
              val oldC = if (t.commitIndex <= nextLog.length()) t.commitIndex else nextLog.length()
              val nextC = advanceFollowerCommit(oldC, l.commitIndex, nextLog.length())
              val tNext: ANode = {
                ...t,
                currentTerm: max2(t.currentTerm, l.currentTerm),
                votedFor: if (l.currentTerm > t.currentTerm) "" else t.votedFor,
                role: "follower",
                log: nextLog,
                commitIndex: nextC,
                matchIndex: ZERO_MATCH,
              }
              val lNext: ANode = {
                ...l,
                matchIndex: l.matchIndex.set(target, max2(l.matchIndex.get(target), l.log.length())),
              }
              val newConf = hasConflict(committedEntry, nextLog, oldC, nextC)
              val staleAcc = l.currentTerm < t.currentTerm
              val fig8Now = (lNext.commitIndex + 1).to(lNext.log.length()).exists(idx =>
                lNext.log[idx - 1].term < lNext.currentTerm and
                isQuorum(countReplicatedAt(matchList(lNext.matchIndex), idx), CLUSTER_SIZE)
              )
              all {
                nodes' = nodes.set(target, tNext).set(leader, lNext),
                leadersByTerm' = leadersByTerm,
                committedEntry' = recordEntries(committedEntry, nextLog, oldC, nextC),
                committedTerm' = recordTerms(committedTerm, max2(t.currentTerm, l.currentTerm), oldC, nextC),
                commitConflict' = (commitConflict or newConf or (t.commitIndex > nextLog.length())),
                contractsOk' = (contractsOk and accReq and mergeOk and not(staleAcc)),
                figure8GuardedWitness' = (figure8GuardedWitness or fig8Now),
              }
            }
          }
        }
      } else all {
        nodes' = nodes,
        leadersByTerm' = leadersByTerm,
        committedEntry' = committedEntry,
        committedTerm' = committedTerm,
        commitConflict' = commitConflict,
        contractsOk' = (contractsOk and accReq),
        figure8GuardedWitness' = figure8GuardedWitness,
      },
    }
  }

  action advanceCommit(leader: str): bool = {
    val n = nodes.get(leader)
    val mList = matchList(n.matchIndex)
    val cReq = computeCommitIndex_requires(n.log, mList, CLUSTER_SIZE, n.currentTerm, n.commitIndex)
    val validCommit = computeCommitIndex_valid(n.log, mList, CLUSTER_SIZE, n.currentTerm, n.commitIndex)
    all {
      leader.in(NODE_SET),
      n.role == "leader",
      n.commitIndex < n.log.length(),
      validCommit.size() > 0,
      nondet nextCommit = validCommit.oneOf()
      val newConf = hasConflict(committedEntry, n.log, n.commitIndex, nextCommit)
      all {
        nodes' = nodes.set(leader, { ...n, commitIndex: nextCommit }),
        leadersByTerm' = leadersByTerm,
        committedEntry' = recordEntries(committedEntry, n.log, n.commitIndex, nextCommit),
        committedTerm' = recordTerms(committedTerm, n.currentTerm, n.commitIndex, nextCommit),
        commitConflict' = (commitConflict or newConf),
        contractsOk' = (contractsOk and cReq),
        figure8GuardedWitness' = figure8GuardedWitness,
      }
    }
  }

  action step = any {
    {
      nondet cand = NODE_SET.oneOf()
      nondet peer = NODE_SET.exclude(Set(cand)).oneOf()
      val hi = max2(nodes.get(cand).currentTerm, nodes.get(peer).currentTerm)
      val candTerms = Set(1, max2(1, hi), hi + 1).filter(t => t >= 1 and t <= MAX_TERM)
      all {
        candTerms.size() > 0,
        nondet term = candTerms.oneOf()
        elect(cand, term, peer),
      }
    },
    all {
      val leaders = NODE_SET.filter(id => nodes.get(id).role == "leader" and nodes.get(id).log.length() < MAX_LOG)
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
        nondet prevIdx = 0.to(nodes.get(leader).log.length() - 1).oneOf()
        replicate(leader, target, prevIdx),
      },
    },
    all {
      val leaders = NODE_SET.filter(id => nodes.get(id).role == "leader" and nodes.get(id).commitIndex < nodes.get(id).log.length())
      all {
        leaders.size() > 0,
        nondet leader = leaders.oneOf()
        advanceCommit(leader),
      },
    },
  }

  val ElectionSafetyInv =
    leadersByTerm.keys().forall(t => leadersByTerm.get(t).size() <= 1)

  val LogMatchingInv =
    NODE_SET.forall(s => isTermMonotonic(nodes.get(s).log)) and
    NODE_SET.forall(s1 =>
      NODE_SET.forall(s2 => {
        val l1 = nodes.get(s1).log
        val l2 = nodes.get(s2).log
        val minLen = if (l1.length() < l2.length()) l1.length() else l2.length()
        0.to(minLen - 1).forall(i =>
          (l1[i].term == l2[i].term) implies logsAgreeUpTo(l1, l2, i + 1)
        )
      })
    )

  val LeaderCompletenessInv =
    NODE_SET.forall(s => {
      val n = nodes.get(s)
      n.role == "leader" implies
        committedEntry.keys().forall(idx =>
          (n.currentTerm >= committedTerm.get(idx)) implies
            (idx <= n.log.length() and n.log[idx - 1] == committedEntry.get(idx))
        )
    })

  val StateMachineSafetyInv =
    not(commitConflict) and
    NODE_SET.forall(s => {
      val n = nodes.get(s)
      n.commitIndex <= n.log.length() and
      1.to(n.commitIndex).forall(idx =>
        idx.in(committedEntry.keys()) and n.log[idx - 1] == committedEntry.get(idx)
      )
    })

  val RaftSafety =
    contractsOk and
    ElectionSafetyInv and
    LogMatchingInv and
    LeaderCompletenessInv and
    StateMachineSafetyInv

  observation figure8GuardedObs = figure8GuardedWitness
}
