# `raft-lemmascript` — Raft Consensus Reference Implementation in TypeScript

A runnable TypeScript Raft consensus library and replicated KV store built on [**LemmaScript**](https://github.com/midspiral/LemmaScript) + [**`lemmascript-quint`**](https://github.com/midspiral/lemmascript-quint) + [**Quint**](https://quint-lang.org/), combining **deductively verified pure helper functions**, **simulated Quint protocol models**, and an **empirically tested async runtime**.

[RaftNode](src/node.ts) implements elections, log replication, snapshots and joint-consensus membership changes. [RaftServer](src/server.ts) coordinates [file-backed storage](src/storage.ts), [HTTP transport](src/transport.ts) and the [key-value state machine](src/kv.ts). The runtime enables Pre-Vote by default.

**[What is proved?](VERIFICATION.md)** Start with a four-entry log to see why compaction preserves application state, what the proof assumes and where the server still depends on tests.

- [Tutorial](TUTORIAL.md) walks through the demos and verification tools.
- [Design](DESIGN.md) describes the architecture and contract mutation experiments.
- [Limitations](LIMITATIONS.md) covers runtime assumptions and omitted features.
- [Retrospective](RETROSPECTIVE.md) records which bugs each layer caught.

## Two Live Demos

### 1. Interactive Browser Demo ([try live web demo](https://midspiral.github.io/raft-lemmascript/))

Try it directly in your browser at **[midspiral.github.io/raft-lemmascript](https://midspiral.github.io/raft-lemmascript/)**, or run it locally:

```sh
npm install
npm run dev
```

Open the local URL printed by Vite (or the live link above) for two tabs:
- **Why Raft Needs Its Rules:** Step through **Raft Figure 8 (§5.4.2)** with a live **`Verified Rule: ON / OFF`** toggle to watch `Leader Completeness` and `State Machine Safety` break when the guard is removed, plus **Reordered Packet (§5.3)** and **Stale Leader Fencing**.
- **Live KV Cluster:** Runs real async [`RaftServer`](src/server.ts) + [`RaftNode`](src/node.ts) + [`KVStateMachine`](src/kv.ts) nodes directly in the browser with real election timers, `PUT`/`DEL`/burst writes, **Kill / Restart**, **Partition / Heal**, automatic **§7 Snapshot Compaction + `InstallSnapshot`**, and 1-click **§6 Joint-Consensus Reconfiguration** (`{s2,s3,s4}` or 5-node expansion).

### 2. Real Multi-Process OS Cluster Demo (`SIGKILL`, Disk WAL, §7 Snapshots, §6 Reconfiguration)

Run a single command to spawn **4 real Node.js OS processes** communicating over loopback TCP/HTTP with `FileStorage` WAL files on disk, `SIGKILL` the leader process, watch failover & disk-WAL recovery, and dynamically reconfigure `{s1,s2,s3} → {s2,s3,s4}` live:

```sh
npm run demo:cluster
```

Or run nodes manually in separate terminals:

```sh
npm run kv:node -- --id=s1 --port=7001 --client-port=8001 --peers=s2=http://127.0.0.1:7002,s3=http://127.0.0.1:7003 --data=.data/s1.raft.json
npm run kv:node -- --id=s2 --port=7002 --client-port=8002 --peers=s1=http://127.0.0.1:7001,s3=http://127.0.0.1:7003 --data=.data/s2.raft.json
npm run kv:node -- --id=s3 --port=7003 --client-port=8003 --peers=s1=http://127.0.0.1:7001,s2=http://127.0.0.1:7002 --data=.data/s3.raft.json
```

Check status, write to the leader, `kill -9` the leader, restart it from its WAL file, or dynamically reconfigure membership:

```sh
curl http://127.0.0.1:8001/status
curl -X PUT http://127.0.0.1:8001/kv/greeting -d "hello-raft"
curl http://127.0.0.1:8002/kv/greeting
curl -X POST http://127.0.0.1:8001/cluster/reconfigure -d '{"members":["s2","s3","s4"],"urls":{"s4":"http://127.0.0.1:7004"}}'
```

## Commands

```sh
npm run dev                 # Interactive Raft & Figure 8 visualizer (Vite)
npm run build               # Typecheck + production bundle
npm run verify:core         # Check the Dafny proofs
npm run quint:check         # Run bounded Quint simulations
npm test                    # Run the runtime, conformance and fault-injection tests
npm run test:nc             # Run the negative controls separately
npm run test:mbt            # Replay model traces against TypeScript
npm run test:mbt:integrated # Replay the integrated model only
npm run test:mutate         # Exercise the Quint contracts under mutation
npm run verify:all          # Build and run the verification suites
```
