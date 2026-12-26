# Limitations, Trust Boundary & Non-Goals

`raft-lemmascript` is a **reference implementation** of core Raft (Ongaro & Ousterhout §§5, 6, 7, plus §8 election no-op) in TypeScript combining **deductively verified pure helper functions**, **simulated Quint protocol models**, and an **empirically tested async runtime**. It is real and runnable across independent OS processes over TCP/HTTP with crash-safe disk persistence—and it is **not** a drop-in production replacement for `etcd/raft` or `TiKV/raft-rs`.

This document states exactly what is **deductively proved**, what is **simulated**, what is **empirically tested**, and what is **not implemented**.

---

## 1. Raft Protocol Features Not Yet Implemented

| Feature | Raft Reference | Current Behavior in `raft-lemmascript` | Impact |
|---|---|---|---|
| **Linearizable reads (`ReadIndex` / Leases)** | Dissertation §6.4 | Reads query local state machine directly (`GET /kv/<key>`, `KVStateMachine.get`). | Followers—or a partitioned leader before it notices a higher term—can serve **stale reads**. |
| **Exactly-once client semantics** | Dissertation §6.3 | No `(clientId, sequenceNumber)` deduplication table in `RaftNode` or `KVStateMachine`. | Retrying a non-idempotent command after a leader crash right before replying can execute it **twice**. |
| **Pre-Vote (in Quint models)** | Dissertation §9.6 | Implemented in runtime (`RaftNode` / `RaftServer`, enabled by default via `preVote: true` alongside leader **CheckQuorum** and follower leader-lease `RequestVote` guards), **not** modeled in `specs/raft.qnt`. | Pre-Vote + CheckQuorum prevent isolated or asymmetrically partitioned nodes from starving elections or inflating terms in the runtime, but are empirically tested rather than proved in Quint/MBT. |
| **Chunked / streaming `InstallSnapshot`** | Paper §7 (Fig. 13) | Snapshot payload is sent in a single `InstallSnapshotReq` JSON message (`offset` / `done` chunking omitted). | Fine for small/medium state machines; unsuitable for multi-hundred-MB snapshots. |
| **Leader transfer** | Dissertation §3.10 | Not implemented. | Rolling upgrades rely on normal election timeouts after stopping a leader. |
| **Non-voting learners (pre-catchup phase)** | Dissertation §4.2.1 | Brand-new nodes start non-voting (`join: true` / `initialMembers: []`, so they cannot start elections before joining), and enter voting directly via Joint Consensus ($C_{\text{old,new}}$) once proposed, catching up via `InstallSnapshot` / `AppendEntries`. | No separate learner-promotion stage before entering $C_{\text{old,new}}$, so adding a node with a large snapshot can temporarily stall commits until it catches up. |
| **Single-server membership changes** | Dissertation §4.1 | Uses full **Joint Consensus** (§6) only. | Safe for arbitrary multi-node swaps in one step, but requires two log commits ($C_{\text{old,new}}$ then $C_{\text{new}}$). |

---

## 2. Storage, Networking & Performance Trade-offs

- **Full-file JSON WAL rewrites ([`FileStorage`](src/storage.ts)):** Every durable transition writes the entire persisted state (`formatVersion: 3`, `currentTerm`, `votedFor`, snapshot metadata/data, validated `snapshotConfig`, and active log suffix with structured `EntryPayload` variants `"command" | "config" | "noop"`) to `<file>.tmp`, calls `fsync`, atomically `rename`s over `<file>`, and `fsync`s the parent directory. This is crash-safe against torn writes, but costs $O(\text{log suffix} + \text{snapshot})$ I/O per RPC rather than $O(\Delta)$ like a segmented append-only WAL. **No automatic WAL or mixed-version RPC migration:** [`src/codec.ts`](src/codec.ts) explicitly rejects every WAL whose `formatVersion !== 3` (including unversioned WALs and legacy v2 flat `{ term, command, kind }` WALs) and every RPC whose `protocolVersion !== 2` or whose entries/configs fail structural and member-uniqueness validation (HTTP `400` in `HttpTransport` and fail-closed rejection in `RaftNode.stepMessage`).
- **Unauthenticated plaintext HTTP ([`HttpTransport`](src/transport.ts)):** Uses `node:http` with JSON-encoded RPCs, no TLS/mTLS, no authentication, no RPC batching/pipelining, and no connection-level backpressure.
- **In-memory log suffix:** The uncompacted log suffix and current snapshot string live in Node.js heap memory; periodic compaction (`snapshotThreshold`) bounds log growth, not state-machine size.
- **Client HTTP proxy / leader redirect:** [`src/kv-cli.ts`](src/kv-cli.ts) returns HTTP `409` with `leaderId` when a write hits a follower rather than transparently forwarding writes to the leader.
- **No dynamic peer discovery:** Adding a new member over `HttpTransport` requires registering its RPC URL across existing nodes (`POST /cluster/peers`) before committing reconfiguration.

---

## 3. Verification Boundaries (What Is Proved vs. Simulated vs. Tested)

| Component | Verification Level | What Could Still Go Wrong |
|---|---|---|
| **Pure consensus helpers, recovery equivalence & `DurabilityGate`** ([`src/raft.ts`](src/raft.ts) + [`src/raft.dfy`](src/raft.dfy) + [`proofs/raft_recovery.dfy`](proofs/raft_recovery.dfy)) | **Deductively proved** in Dafny (**237 VCs, 0 errors**, zero axioms) for all cluster sizes $N \ge 1$, log lengths $L \ge 0$, and abstract `StateMachineSpec<S>` satisfying the Codec Round-Trip and Reset laws. | Concrete state-machine laws (`KVStateMachine` JSON round-trip, prototype-key preservation, index fidelity, reset) are discharged empirically via `KVRefModel` / `assertStateMachineContract` rather than proved over V8's `JSON`. Also trusts LemmaScript's TS→Dafny transpiler and Dafny/Z3. |
| **Protocol specs** ([`specs/raft.qnt`](specs/raft.qnt), [`raft_snapshot.qnt`](specs/raft_snapshot.qnt), [`raft_membership.qnt`](specs/raft_membership.qnt), [`raft_integrated.qnt`](specs/raft_integrated.qnt)) | **Randomized simulation** in Quint (`--backend=typescript`: 4,600 traces across 6 modules including `raft_expansion` and `raft_integrated`, 10/10 `quint test` scenarios, 29/29 enforced non-vacuity observations; mutation suite tests 30 clauses: 19 killed, 7 survived, 2 emit-error, 2 typecheck-error, 0 runtime-error). | **Not exhaustively model-checked with TLC yet** (requires JVM). Finite cluster bounds (3 nodes for §5/§7, 4 nodes for integrated, 5 nodes for §6 swap & 3→5 expansion). Safety invariants, effect authorization, and recovery equivalence only—**liveness** (progress/termination under partial synchrony) is not checked. |
| **Sans-I/O node** ([`src/node.ts`](src/node.ts)) | **Empirically tested** via three-tier `quint-connect` MBT (16,673 total steps, 0 diffs): `test/mbt-node.ts` (120 traces / 5,497 steps against `specs/raft.qnt`) and **zero-reconstruction** [`test/mbt-integrated.ts`](test/mbt-integrated.ts) (150 traces / 9,016 steps + deterministic overwritten-proposal replay against `specs/raft_integrated.qnt` exercising §5+§6+§7+§8, `DurabilityGate`, ambiguous `persistFail`/`crashBeforeConfirm`, `failApply`, compaction, `InstallSnapshot` onto joiners, `HistoryStateMachine` with/without `reset()`, `ackedClientWrites`, and all 6 RPC bags verbatim with 0 synthetic RPCs) + 65 unit/integration/conformance/negative-control tests. | Bounded randomized replay (4 nodes, `MAX_TERM = 3`, `MAX_LOG = 5` in integrated MBT); Pre-Vote, CheckQuorum, follower leader-lease guards, and 3→5 expansion paths in `RaftNode` are covered by unit/integration tests rather than integrated MBT. |
| **Async runtime, I/O & UI** ([`src/server.ts`](src/server.ts), [`src/storage.ts`](src/storage.ts), [`src/transport.ts`](src/transport.ts), [`src/kv-cli.ts`](src/kv-cli.ts), [`src/App.tsx`](src/App.tsx)) | **Empirically tested only** (`test/integration.test.ts` including persistence failure injection, fail-closed recovery, full-cluster restart, and 3→5 expansion under partition, plus `npm run demo:cluster`). | Async queue ordering, timer/timeout edge cases, `JSON.parse`/`JSON.stringify` fidelity, Node.js/OS `fsync` semantics, and HTTP error handling sit **outside** the formal proof. (Both the `RaftServer.propose()` deadlock and the fail-closed persistence gap lived here—see [RETROSPECTIVE.md](RETROSPECTIVE.md).) |

### Trusted Runtime & Caller Assumptions

The runtime `DurabilityGate` and recovery boundary rely on the following discipline from callers and injected callbacks (kept intentionally out of the verified core to preserve a small, zero-overhead API):

- **Reference ownership:** Callers respect ownership of exposed `RaftNode` state references (such as `log`, `snapshotConfig`, `config`, `nextIndex`, `matchIndex`, and `votesGranted`) and do not mutate them in place.
- **Pure, non-reentrant `rng`:** Any injected `rng` callback is pure and non-reentrant (does not call back into `RaftNode` or `RaftServer` during a transition).
- **Synchronous `StateMachine` methods:** `apply`, `snapshot`, `restore`, and `reset` are synchronous.
- **Guarded local-read discipline:** Dirty-read protection (`canReadLocalState` / `RaftServer.readState()`) enforces `canExposeLocalRead(gatePhase, applyStatus)` for reads performed through `RaftServer` (including `GET /kv/<key>` in `src/kv-cli.ts`). External code holding a direct reference to the underlying `StateMachine` instance must observe the same access discipline and avoid reading it directly when `!server.canReadLocalState`.

---

## 4. Toolchain & Reproducibility Caveats

- `npm run verify:core`, `npm run quint:check`, `npm run test:mbt`, `npm run test:mutate`, and the integrated-MBT negative controls in `test/negative-controls.test.ts` (included in `npm test` and `npm run test:nc`) require [Dafny](https://dafny.org) ≥ 4.0 (for `verify:core`) and sibling checkouts of [LemmaScript](https://github.com/midspiral/LemmaScript) (`../LemmaScript`) and [`lemmascript-quint`](https://github.com/midspiral/lemmascript-quint) (`../lemmascript-quint`) (or `LEMMASCRIPT_ROOT` / `LEMMASCRIPT_QUINT_ROOT` env vars).
- `npm run build`, `npm run dev`, `npm run demo:cluster`, and the 57 standalone unit, integration, and `KVRefModel` conformance tests (`npx tsx --test test/raft.test.ts test/integration.test.ts test/state-machine-conformance.test.ts`) work with Node.js ≥ 22 and `npm install` alone.
- See [RETROSPECTIVE.md](RETROSPECTIVE.md) for a detailed breakdown of what each verification layer actually caught vs. missed during development.
