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

## Reused log indices can expire a replacement proposal's waiter early

**Open · P2.** Pre-existing in `src/server.ts`.

`RaftServer.propose()` indexes `pendingProposals` solely by log index (`propIndex`).
When an earlier proposal at `propIndex` is overwritten across a leadership term change
and a later leader proposes a replacement command at the same `propIndex`, the older
proposal's timeout callback can fire and call `this.pendingProposals.delete(propIndex)`,
evicting the replacement proposal's waiter.

**Reproduction.** Propose a command on a leader at index `k` in term `t` that fails to
commit before leadership changes (or whose timer remains armed), then commit a new
proposal at the same index `k` in a higher term `t' > t`. If the earlier timer fires
before the replacement commits, the replacement command applies cleanly on the cluster
while its client receives a timeout error instead of `{ ok: true }`.

**Resolution criteria.** A proposal timeout callback deletes and resolves only its own
`PendingProposal` entry (verifying identity / term before removing `propIndex`), and
overwritten entries clear their timers cleanly when replaced.
