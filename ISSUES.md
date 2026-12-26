# Known issues

## Long logs can overflow the stack and break persist-before-send

**Open · P1.** Reproduced on Node.js 24.24.0.

After a restart, a newly elected leader sent its term-2 no-op at index 20,002
while its write-ahead log still ended at 20,001, and could mark 20,002
committed before persisting it locally. No loss of committed application data
was observed.

**Reproduction.** Both cases used 20,001 uncompacted term-1 entries. The
exact failure threshold depends on the JavaScript runtime.

- **Election.** Restart two members of a three-voter cluster with identical
  logs and `snapshotIndex = 0`. Let one win the other's vote. The winner
  appends a no-op in memory, then `computeJointCommitIndexFrom` scans back
  toward the reset commit index and throws a `RangeError`. The transition
  never returns the persistence request. `RaftServer` keeps processing ticks,
  so the next heartbeat can send the unsaved entry.
- **Replication.** Send a follower an `AppendEntriesReq` with
  `prevLogIdx = 0` and all 20,001 entries already in its log.
  `findFirstConflictFrom` overflows while scanning the matching prefix.

Both scans in `src/raft.ts` use one stack frame per entry examined. Dafny
proves termination, but the JavaScript call stack is finite.

**Resolution criteria.** Both cases complete without stack overflow. If a
transition throws after mutating the node, the server stops sending RPCs
from that state until it recovers from durable storage.
