module search {
  import raft_contracts.* from "../src/raft.contracts"
  export raft_contracts.*

  pure def lastConfigOffsetInPrefix(log: List[LogEntry], count: int): int =
    if (count <= 0) -1
    else range(0, count).foldl(-1, (last, i) =>
      if (EntryPayload_is_config(log[i].payload)) i else last)

  pure def findFirstConflict(log: List[LogEntry], prev: int, entries: List[LogEntry]): int =
    range(0, entries.length()).foldl(entries.length(), (first, i) =>
      if (first < i) first
      else if (prev + i >= log.length() or log[prev + i].term != entries[i].term) i
      else first)

  pure def computeJointCommitIndex(log: List[LogEntry], oldM: List[int], oldN: int,
      newM: List[int], newN: int, joint: bool, term: int, current: int): int =
    if (current >= log.length()) current
    else range(current + 1, log.length() + 1).foldl(current, (last, i) =>
      if (canCommitJointIndex(log, oldM, oldN, newM, newN, joint, term, current, i))
        i else last)
}
