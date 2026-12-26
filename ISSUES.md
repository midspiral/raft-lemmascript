# Known issues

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
