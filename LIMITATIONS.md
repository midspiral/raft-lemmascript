# Limitations, Trust Boundary & Non-Goals

`raft-lemmascript` is a **formally verified reference implementation** of core Raft (Ongaro & Ousterhout §§5, 6, 7) in TypeScript. It is real and runnable across independent OS processes over TCP/HTTP with crash-safe disk persistence—and it is **not** a drop-in production replacement for `etcd/raft` or `TiKV/raft-rs`.

This document states exactly what is **proved**, what is **only tested**, and what is **not implemented**.

---

## 1. Raft Protocol Features Not Yet Implemented

| Feature | Raft Reference | Current Behavior in `raft-lemmascript` | Impact |
|---|---|---|---|
| **Linearizable reads (`ReadIndex` / Leases)** | Dissertation §6.4 | Reads query local state machine directly (`GET /kv/<key>`, `KVStateMachine.get`). | Followers—or a partitioned leader before it notices a higher term—can serve **stale reads**. |
| **Exactly-once client semantics** | Dissertation §6.3 | No `(clientId, sequenceNumber)` deduplication table in `RaftNode` or `KVStateMachine`. | Retrying a non-idempotent command after a leader crash right before replying can execute it **twice**. |
| **Pre-Vote & CheckQuorum** | Dissertation §9.6 | Not implemented. | A partitioned node repeatedly increments `currentTerm` and can disrupt a healthy leader upon rejoining. |
| **Chunked / streaming `InstallSnapshot`** | Paper §7 (Fig. 13) | Snapshot payload is sent in a single `InstallSnapshotReq` JSON message (`offset` / `done` chunking omitted). | Fine for small/medium state machines; unsuitable for multi-hundred-MB snapshots. |
| **Leader transfer** | Dissertation §3.10 | Not implemented. | Rolling upgrades rely on normal election timeouts after stopping a leader. |
| **Non-voting learners** | Dissertation §4.2.1 | New nodes join directly via Joint Consensus ($C_{\text{old,new}}$) and catch up via `InstallSnapshot` / `AppendEntries`. | Adding a brand-new node with a large snapshot can temporarily stall commits until it catches up. |
| **Single-server membership changes** | Dissertation §4.1 | Uses full **Joint Consensus** (§6) only. | Safe for arbitrary multi-node swaps in one step, but requires two log commits ($C_{\text{old,new}}$ then $C_{\text{new}}$). |

---

## 2. Storage, Networking & Performance Trade-offs

- **Full-file JSON WAL rewrites ([`FileStorage`](src/storage.ts)):** Every durable transition writes the entire persisted state (`currentTerm`, `votedFor`, snapshot metadata/data, and active log suffix) to `<file>.tmp`, calls `fsync`, atomically `rename`s over `<file>`, and `fsync`s the parent directory. This is crash-safe against torn writes, but costs $O(\text{log suffix} + \text{snapshot})$ I/O per RPC rather than $O(\Delta)$ like a segmented append-only WAL.
- **Unauthenticated plaintext HTTP ([`HttpTransport`](src/transport.ts)):** Uses `node:http` with JSON-encoded RPCs, no TLS/mTLS, no authentication, no RPC batching/pipelining, and no connection-level backpressure.
- **In-memory log suffix:** The uncompacted log suffix and current snapshot string live in Node.js heap memory; periodic compaction (`snapshotThreshold`) bounds log growth, not state-machine size.
- **Client HTTP proxy / leader redirect:** [`src/kv-cli.ts`](src/kv-cli.ts) returns HTTP `409` with `leaderId` when a write hits a follower rather than transparently forwarding writes to the leader.
- **No dynamic peer discovery:** Adding a new member over `HttpTransport` requires registering its RPC URL across existing nodes (`POST /cluster/peers`) before committing reconfiguration.

---

## 3. Verification Boundaries (What Is Proved vs. What Is Tested)

| Component | Verification Level | What Could Still Go Wrong |
|---|---|---|
| **Pure consensus core** ([`src/raft.ts`](src/raft.ts) + [`src/raft.dfy`](src/raft.dfy)) | **Deductively proved** in Dafny (**107 VCs, 0 errors**, zero axioms) for all cluster sizes $N \ge 1$ and log lengths $L \ge 0$. | Spec-to-reality mismatch: Dafny proves the functions satisfy their written `requires`/`ensures`, not that we didn't forget a contract clause (which is why we run contract mutation testing). Also trusts LemmaScript's TS→Dafny transpiler and Dafny/Z3. |
| **Protocol specs** ([`specs/raft.qnt`](specs/raft.qnt), [`raft_snapshot.qnt`](specs/raft_snapshot.qnt), [`raft_membership.qnt`](specs/raft_membership.qnt)) | **Randomized simulation** in Quint (`--backend=typescript`: 3,200 traces across 4 modules, 12/12 witnesses, 18/22 contract mutations killed). | **Not exhaustively model-checked with TLC yet** (requires JVM). Finite cluster bounds (3 nodes for §5/§7, 5 nodes for §6). Safety invariants only—**liveness** (progress/termination under partial synchrony) is not checked. |
| **Sans-I/O node** ([`src/node.ts`](src/node.ts)) | **Empirically tested** via `quint-connect` MBT (`test/mbt-node.ts`: 60 traces / 2,160 steps against `specs/raft.qnt`) + unit & integration tests. | MBT currently locks §5 (`specs/raft.qnt`) to `RaftNode`. The §7 snapshot and §6 membership paths in `RaftNode` are covered by integration tests and multi-process OS demos, **not yet** by `quint-connect` MBT against `raft_snapshot.qnt` / `raft_membership.qnt`. |
| **Async runtime, I/O & UI** ([`src/server.ts`](src/server.ts), [`src/storage.ts`](src/storage.ts), [`src/transport.ts`](src/transport.ts), [`src/kv-cli.ts`](src/kv-cli.ts), [`src/App.tsx`](src/App.tsx)) | **Integration-tested only** (`test/integration.test.ts`, `npm run demo:cluster`). | Async queue ordering, timer/timeout edge cases, `JSON.parse`/`JSON.stringify` fidelity, Node.js/OS `fsync` semantics, and HTTP error handling sit **outside** the formal proof. (In fact, an async deadlock inside `RaftServer.propose()` was caught by integration testing, not Dafny or Quint—see [RETROSPECTIVE.md](RETROSPECTIVE.md).) |

---

## 4. Toolchain & Reproducibility Caveats

- `npm run verify:core` and `npm run quint:check` require [Dafny](https://dafny.org) ≥ 4.0 and sibling checkouts of [LemmaScript](https://github.com/midspiral/LemmaScript) (`../LemmaScript`) and [`lemmascript-quint`](https://github.com/midspiral/lemmascript-quint) (`../lemmascript-quint`) (or `LEMMASCRIPT` / `LEMMASCRIPT_QUINT_ROOT` env vars).
- `npm test`, `npm run build`, `npm run dev`, and `npm run demo:cluster` work with Node.js ≥ 22 and `npm install` alone.
- See [RETROSPECTIVE.md](RETROSPECTIVE.md) for a detailed breakdown of what each verification layer actually caught vs. missed during development.
