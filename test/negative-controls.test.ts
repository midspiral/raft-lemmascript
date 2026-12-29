/**
 * Consolidated Mandatory Negative-Control Suite (`DESIGN_VERIFICATION.md` §5.3).
 *
 * Each negative control injects a concrete historical (or proactively prevented)
 * bug and asserts that the intended verification layer FAILS loudly:
 *
 *   NC-1a — Malformed/untagged wire or WAL input -> boundary codec (`src/codec.ts`)
 *           and `RaftNode.stepMessage()` reject fail-closed.
 *   NC-1b — Well-formed semantic substitution (`Command("A")` -> `Noop`) passes
 *           wire decoding, MUST fail zero-reconstruction integrated MBT!
 *   NC-2  — Snapshot key loss (faulty `KVStateMachine` dropping `"__proto__"`) ->
 *           MUST fail independent `KVRefModel` conformance.
 *   NC-3  — Pre-persistence or post-failure effect leak -> MUST fail verified
 *           `DurabilityGate` predicates AND integrated MBT.
 *   NC-4  — Missing restart reset on `snapshotIndex === 0` -> MUST fail
 *           integrated MBT on non-idempotent `HistoryStateMachine`.
 *   NC-5a — Empty-config or duplicate-member compaction/snapshot -> MUST fail
 *           verified `canCompactLog`, `canCompactUnderGate`, `canAcceptSnapshot`.
 *   NC-5b — Snapshot-to-index mismatch (`compactTo !== snapshotAppliedIndex`) ->
 *           MUST fail verified `canCompactLog` and `RaftNode.compact()`.
 *   NC-6  — Weakened protocol contract / mutation regression -> MUST fail
 *           `verifyMutationReport` in `scripts/mutate.mjs`.
 */

import { test } from "node:test";
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { delimiter, join, relative, resolve } from "node:path";
import {
  RPC_PROTOCOL_VERSION,
  WAL_FORMAT_VERSION,
  commandEntry,
  configEntry,
  decodePersistedState,
  decodeRaftMessage,
  noopEntry,
} from "../src/codec";
import { KVStateMachine } from "../src/kv";
import { RaftNode, type RaftMessage } from "../src/node";
import {
  canAcceptSnapshot,
  canCompactLog,
  canCompactUnderGate,
  canSendAppendResponse,
  canSendInstallSnapshotResponse,
  canSendVoteResponse,
  hasValidConfigAfterPrefix,
  isValidVotingConfig,
} from "../src/raft";
import { runIntegratedMBT } from "./mbt-integrated-harness";
import { KVRefModel, assertStateMachineContract, kvCmd, observeKV } from "./kv-conformance-lib";

test("NC-1a: malformed, unversioned, untagged, duplicate-member, and sparse wire/WAL inputs fail closed", () => {
  // 1. Legacy unversioned / v2 WAL rejected by strict v3 codec
  assert.throws(
    () =>
      decodePersistedState({
        currentTerm: 1,
        votedFor: "s1",
        snapshotIndex: 0,
        snapshotTerm: 0,
        snapshotData: "",
        snapshotConfig: { oldMembers: ["s1"], newMembers: ["s1"], inJoint: false },
        log: [{ term: 1, command: "__raft_noop__" }],
      }),
    /Unsupported Raft WAL formatVersion/,
  );
  assert.throws(
    () =>
      decodePersistedState({
        formatVersion: 2,
        currentTerm: 1,
        votedFor: "s1",
        snapshotIndex: 0,
        snapshotTerm: 0,
        snapshotData: "",
        snapshotConfig: { oldMembers: ["s1"], newMembers: ["s1"], inJoint: false },
        log: [{ term: 1, command: "A", kind: "command" }],
      }),
    /Unsupported Raft WAL formatVersion/,
  );

  // 2. Duplicate voters in WAL config rejected
  assert.throws(
    () =>
      decodePersistedState({
        formatVersion: WAL_FORMAT_VERSION,
        currentTerm: 1,
        votedFor: "s1",
        snapshotIndex: 1,
        snapshotTerm: 1,
        snapshotData: "{}",
        snapshotConfig: { oldMembers: ["s1", "s1"], newMembers: ["s1", "s1"], inJoint: false },
        log: [],
      }),
    /valid unique voting configuration/,
  );

  // 3. Unversioned or untagged AppendEntriesReq rejected by decodeRaftMessage & RaftNode without mutating state
  const joiner = new RaftNode({ id: "s4", initialMembers: [] });
  const badRpc = {
    protocolVersion: RPC_PROTOCOL_VERSION,
    type: "AppendEntriesReq",
    term: 5,
    from: "s1",
    to: "s4",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [{ term: 5, command: "untagged" }],
    leaderCommit: 1,
  } as unknown as RaftMessage;
  assert.throws(() => decodeRaftMessage(badRpc), /valid semantic LogEntry/);
  const ready = joiner.stepMessage(badRpc);
  assert.equal(ready.persist, undefined);
  assert.equal(joiner.currentTerm, 0);
  assert.equal(joiner.log.length, 0);
  assert.equal(ready.messages[0]?.type, "AppendEntriesResp");
  if (ready.messages[0]?.type === "AppendEntriesResp") {
    assert.equal(ready.messages[0].success, false);
  }

  // 4. Present payload objects with missing tag, unknown tag, or malformed variant fields fail closed on BOTH WAL & RPC
  const badEntries: unknown[] = [
    { term: 1, payload: {} },
    { term: 1, payload: { tag: undefined } },
    { term: 1, payload: { tag: "unknown_variant", command: "A" } },
    { term: 1, payload: { tag: "command" } },
    { term: 1, payload: { tag: "command", command: 123 } },
    { term: 1, payload: { tag: "config", oldMembers: ["s1"], newMembers: ["s1"] } },
    { term: 1, payload: { tag: "config", oldMembers: ["s1", "s1"], newMembers: ["s1"], inJoint: false } },
  ];
  for (const badEntry of badEntries) {
    assert.throws(
      () =>
        decodePersistedState({
          formatVersion: WAL_FORMAT_VERSION,
          currentTerm: 1,
          votedFor: "s1",
          snapshotIndex: 0,
          snapshotTerm: 0,
          snapshotData: "",
          snapshotConfig: { oldMembers: ["s1"], newMembers: ["s1"], inJoint: false },
          log: [badEntry],
        }),
      /Unsupported or corrupt persisted Raft log entry/,
      `WAL decoder must reject malformed payload ${JSON.stringify(badEntry)}`,
    );

    const badPayloadRpc = {
      protocolVersion: RPC_PROTOCOL_VERSION,
      type: "AppendEntriesReq",
      term: 6,
      from: "s1",
      to: "s4",
      prevLogIdx: 0,
      prevLogTerm: 0,
      entries: [badEntry],
      leaderCommit: 1,
    } as unknown as RaftMessage;
    assert.throws(
      () => decodeRaftMessage(badPayloadRpc),
      /valid semantic LogEntry/,
      `RPC decoder must reject malformed payload ${JSON.stringify(badEntry)}`,
    );
    const rej = joiner.stepMessage(badPayloadRpc);
    assert.equal(rej.persist, undefined);
    assert.equal(joiner.currentTerm, 0);
    assert.equal(joiner.log.length, 0);
    assert.equal(rej.messages[0]?.type, "AppendEntriesResp");
    if (rej.messages[0]?.type === "AppendEntriesResp") {
      assert.equal(rej.messages[0].success, false);
    }
  }
});

test("NC-1b: well-formed semantic Command->Noop substitution passes decoder but FAILS integrated MBT", async () => {
  // Confirm a substituted Noop entry IS syntactically valid under the wire decoder
  const substitutedRpc: RaftMessage = {
    protocolVersion: RPC_PROTOCOL_VERSION,
    type: "AppendEntriesReq",
    term: 1,
    from: "s1",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [noopEntry(1)],
    leaderCommit: 0,
  };
  assert.doesNotThrow(() => decodeRaftMessage(substitutedRpc));

  // Inject Command("A") -> Noop substitution into real RaftNode's outgoing AppendEntriesReq emissions!
  // Zero-reconstruction integrated MBT MUST detect the semantic mismatch and throw.
  await assert.rejects(
    () =>
      runIntegratedMBT({
        nTraces: 15,
        maxSteps: 50,
        seed: "0x42",
        checkRequiredActions: false,
        mutateEmittedMessage(msg) {
          if (msg.type !== "AppendEntriesReq") return msg;
          return {
            ...msg,
            entries: msg.entries.map(e =>
              e.payload.tag === "command" && e.payload.command === "A" ? noopEntry(e.term) : e,
            ),
          };
        },
      }),
    /MBT state mismatch|never emitted AppendEntriesReq/,
    "NC-1b: Command->Noop semantic substitution must fail integrated MBT",
  );
});

test("NC-2: faulty KVStateMachine dropping __proto__ on snapshot FAILS independent KVRefModel conformance", () => {
  class BuggyProtoDropKV extends KVStateMachine {
    override snapshot(): string {
      const parsed = JSON.parse(super.snapshot()) as {
        lastAppliedIndex: number;
        pairs: [string, string][];
      };
      return JSON.stringify({
        lastAppliedIndex: parsed.lastAppliedIndex,
        pairs: parsed.pairs.filter(([k]) => k !== "__proto__"),
      });
    }
  }

  assert.throws(
    () =>
      assertStateMachineContract({
        name: "NC-2 BuggyProtoDropKV",
        create: () => new BuggyProtoDropKV(),
        observe: sm => observeKV(sm, ["__proto__", "k1"]),
        entries: [
          commandEntry(1, kvCmd({ op: "set", key: "__proto__", value: "must-survive" })),
          commandEntry(1, kvCmd({ op: "set", key: "k1", value: "v1" })),
        ],
        reference: (entries, upTo) => {
          const { model, results } = KVRefModel.replayLog(entries, upTo);
          return { obs: model.observe(), results };
        },
      }),
    /snapshot restore diverged|must-survive|AssertionError/i,
    "NC-2: snapshot key loss must fail independent KVRefModel conformance",
  );
});

test("NC-3: pre-persistence or post-failure effect leak FAILS DurabilityGate and integrated MBT", async () => {
  // 1. Direct DurabilityGate checks block awaiting_persist and halted
  const follower = new RaftNode({ id: "s2", initialMembers: ["s1", "s2", "s3"] });
  const aeReq: RaftMessage = {
    protocolVersion: RPC_PROTOCOL_VERSION,
    type: "AppendEntriesReq",
    term: 1,
    from: "s1",
    to: "s2",
    prevLogIdx: 0,
    prevLogTerm: 0,
    entries: [commandEntry(1, "A")],
    leaderCommit: 1,
  };
  const stage1 = follower.stepMessage(aeReq);
  assert.ok(stage1.persist);
  assert.equal(follower.gatePhase, "awaiting_persist");
  assert.equal(stage1.messages.length, 0);

  const pendingDurable = {
    currentTerm: stage1.persist.currentTerm,
    votedFor: stage1.persist.votedFor,
    snapshotIndex: stage1.persist.snapshotIndex,
    snapshotTerm: stage1.persist.snapshotTerm,
    snapshotData: stage1.persist.snapshotData,
    snapshotConfig: stage1.persist.snapshotConfig,
    log: stage1.persist.log,
  };
  assert.equal(canSendAppendResponse("awaiting_persist", pendingDurable, 0, 0, aeReq.entries, 1, true, 1), false);
  assert.equal(canSendVoteResponse("awaiting_persist", { ...pendingDurable, votedFor: "s1" }, 1, "s1", true), false);
  assert.equal(
    canSendInstallSnapshotResponse("halted", { ...pendingDurable, snapshotIndex: 1 }, 1, 1, pendingDurable.snapshotConfig, 1, true, 1),
    false,
  );

  follower.failPersist();
  assert.equal(follower.gatePhase, "halted");
  assert.equal(follower.stepMessage(aeReq).messages.length, 0);

  // 2. Integrated MBT MUST catch a driver that leaks AppendEntriesResp before confirmPersist()!
  await assert.rejects(
    () =>
      runIntegratedMBT({
        nTraces: 15,
        maxSteps: 50,
        seed: "0x42",
        checkRequiredActions: false,
        leakPrePersistMessages: true,
      }),
    /MBT state mismatch/,
    "NC-3: leaking pre-persistence AppendEntriesResp must fail integrated MBT",
  );
});

test("NC-4: skipping restart reset on snapshotIndex === 0 FAILS integrated MBT on HistoryStateMachine", async () => {
  await assert.rejects(
    () =>
      runIntegratedMBT({
        nTraces: 35,
        maxSteps: 65,
        seed: "0x42",
        checkRequiredActions: false,
        skipRestartReset: true,
      }),
    /MBT state mismatch/,
    "NC-4: skipping reset on snapshotIndex===0 restart must fail integrated MBT",
  );
});

test("NC-5a: empty-config and duplicate-member compaction or snapshot install FAIL verified guards and Quint RecoveryEquivalenceInv", () => {
  const emptyCfg = { oldMembers: [] as string[], newMembers: [] as string[], inJoint: false };
  const dupCfg = { oldMembers: ["s1", "s1"], newMembers: ["s1", "s1"], inJoint: false };
  const validJoint = { oldMembers: ["s1", "s2", "s3"], newMembers: ["s2", "s3", "s4"], inJoint: true };
  const joinerLog = [noopEntry(1), commandEntry(1, "A"), configEntry(1, validJoint)];

  assert.equal(isValidVotingConfig(emptyCfg), false);
  assert.equal(isValidVotingConfig(dupCfg), false);
  assert.equal(hasValidConfigAfterPrefix(emptyCfg, joinerLog, 2), false);
  assert.equal(canCompactLog(0, 3, 2, 2, emptyCfg, joinerLog, 2), false);
  assert.equal(
    canCompactUnderGate(
      "ready",
      "synced",
      {
        currentTerm: 1,
        votedFor: "",
        snapshotIndex: 0,
        snapshotTerm: 0,
        snapshotData: "",
        snapshotConfig: emptyCfg,
        log: joinerLog,
      },
      3,
      2,
      2,
      2,
    ),
    false,
  );
  assert.equal(canAcceptSnapshot(1, 2, 0, 0, 3, emptyCfg), false);
  assert.equal(canAcceptSnapshot(1, 2, 0, 0, 3, dupCfg), false);

  // Also prove directly in Quint that injecting an empty-config or duplicate-member
  // snapshot into `specs/raft_integrated.qnt` violates `RecoveryEquivalenceInv`!
  const localBin = resolve("node_modules/.bin");
  const env = { ...process.env, PATH: `${localBin}${delimiter}${process.env.PATH || ""}` };
  const origSpec = readFileSync(resolve("specs/raft_integrated.qnt"), "utf8");
  const contractsPath = resolve("src/raft.contracts");
  const searchPath = resolve("specs/search");
  const workDir = mkdtempSync(join(tmpdir(), "raft-nc5a-"));
  try {
    const relContracts = relative(workDir, contractsPath).replace(/\\/g, "/");
    const relSearch = relative(workDir, searchPath).replace(/\\/g, "/");
    const baseSpec = origSpec
      .replace(
        'from "../src/raft.contracts"',
        `from "${relContracts.startsWith(".") ? relContracts : `./${relContracts}`}"`,
      )
      .replace(
        'from "./search"',
        `from "${relSearch.startsWith(".") ? relSearch : `./${relSearch}`}"`,
      );

    const cases: { name: string; targetNode: string; injectedCfg: string }[] = [
      {
        name: "empty-config snapshot on joiner s4",
        targetNode: "s4",
        injectedCfg: "EMPTY_CFG",
      },
      {
        name: "duplicate-member snapshot on s1",
        targetNode: "s1",
        injectedCfg: '{ oldMembers: ["s1", "s1"], newMembers: ["s1", "s1"], inJoint: false }',
      },
    ];

    for (const c of cases) {
      const injectedAction = `
  action nc5aInjectInvalidSnapshot: bool = {
    val n = nodes.get("${c.targetNode}")
    val badSnapD: DurableState = {
      ...n.durable,
      currentTerm: 1,
      snapshotIndex: 1,
      snapshotTerm: 1,
      snapshotData: "snap",
      snapshotConfig: ${c.injectedCfg},
      log: [],
    }
    all {
      nodes' = nodes.set("${c.targetNode}", {
        ...n,
        disk: badSnapD,
        durable: badSnapD,
        commitIndex: 1,
        lastApplied: 1,
        applyStatus: "synced",
        config: ${c.injectedCfg},
        lastConfigIndex: 1,
      }),
      keepNetwork,
      leadersByTerm' = leadersByTerm,
      globalCommitted' = globalCommitted.put(1, { term: 1, payload: Noop }),
      globalCommittedTerm' = globalCommittedTerm.put(1, 1),
      commitConflict' = commitConflict,
      authOk' = authOk,
      keepAuthorized,
      ackedClientWrites' = ackedClientWrites,
      faultsLeft' = faultsLeft,
      applyFaultsLeft' = applyFaultsLeft,
      keepWitnesses,
    }
  }
`;
      const mutated = baseSpec
        .replace("  // ── Next-State Relation", `${injectedAction}\n  // ── Next-State Relation`)
        .replace(/action step = (?:any )?\{[\s\S]*?\n  \}/, "action step = nc5aInjectInvalidSnapshot");
      assert.ok(
        mutated.includes("action step = nc5aInjectInvalidSnapshot"),
        `NC-5a (${c.name}): failed to patch step action in specs/raft_integrated.qnt`,
      );
      const specFile = join(workDir, `nc5a_${c.targetNode}.qnt`);
      writeFileSync(specFile, mutated, "utf8");

      const run = spawnSync(
        "quint",
        [
          "run",
          specFile,
          "--main=raft_integrated",
          "--backend=typescript",
          "--invariant=RecoveryEquivalenceInv",
          "--max-samples=1",
          "--max-steps=1",
          "--seed=0x42",
        ],
        { encoding: "utf8", env },
      );
      const output = `${run.stdout ?? ""}\n${run.stderr ?? ""}`;
      assert.notEqual(
        run.status,
        0,
        `NC-5a (${c.name}): Quint must exit non-zero on injected invalid snapshot; output:\n${output}`,
      );
      assert.match(
        output,
        /violation/i,
        `NC-5a (${c.name}): Quint must report a RecoveryEquivalenceInv violation; output:\n${output}`,
      );
    }
  } finally {
    rmSync(workDir, { recursive: true, force: true });
  }
});

test("NC-5b: snapshot-to-index mismatch (compactTo !== snapshotAppliedIndex) FAILS verified canCompactLog and RaftNode.compact()", () => {
  const s1 = new RaftNode({ id: "s1", initialMembers: ["s1"], appendNoOpOnElection: false });
  s1.startElection();
  s1.confirmPersist();
  const r1 = s1.propose("A");
  s1.confirmPersist();
  assert.equal(s1.confirmApplied(r1.index!), true);
  const r2 = s1.propose("B");
  s1.confirmPersist();
  assert.equal(s1.confirmApplied(r2.index!), true);

  assert.equal(canCompactLog(0, 2, 2, 2, s1.snapshotConfig, s1.log, 1), false);
  assert.equal(canCompactLog(0, 2, 2, 1, s1.snapshotConfig, s1.log, 2), false);
  assert.equal(s1.compact(1, "snap-from-index-2", 2).ok, false);
  assert.equal(s1.compact(2, "snap-from-index-1", 1).ok, false);
  assert.equal(s1.snapshotIndex, 0);
});

test("NC-6: weakened protocol contract / mutation regression FAILS verifyMutationReport gate and mutate CLI exits non-zero", async () => {
  const mutateUrl = new URL("../scripts/mutate.mjs", import.meta.url).href;
  const { MUTATION_SUITES, verifyMutationReport } = (await import(mutateUrl)) as {
    MUTATION_SUITES: Record<
      string,
      {
        expected: {
          killed: string[];
          allowedSurvived: string[];
          allowedEmitError: string[];
          allowedTypecheckError: string[];
        };
      }
    >;
    verifyMutationReport: (suiteName: string, report: unknown, expected: unknown) => string[];
  };

  const core = MUTATION_SUITES.core;
  const passing = {
    sourceFile: "src/raft.ts",
    specFile: "specs/raft.qnt",
    invariant: "RaftSafety",
    baselineOk: true,
    summary: { total: 16, killed: 10, survived: 2, emitError: 2, typecheckError: 2, runtimeError: 0 },
    results: [
      ...core.expected.killed.map(label => ({
        clauseLabel: label,
        clausePreview: label,
        status: "killed",
        counterexampleSteps: 5,
        durationMs: 1,
      })),
      ...core.expected.allowedSurvived.map(label => ({
        clauseLabel: label,
        clausePreview: label,
        status: "survived",
        durationMs: 1,
      })),
      ...core.expected.allowedEmitError.map(label => ({
        clauseLabel: label,
        clausePreview: label,
        status: "emit-error",
        durationMs: 1,
      })),
      ...core.expected.allowedTypecheckError.map(label => ({
        clauseLabel: label,
        clausePreview: label,
        status: "typecheck-error",
        durationMs: 1,
      })),
    ],
  };

  const regressed = {
    ...passing,
    summary: { total: 16, killed: 9, survived: 3, emitError: 2, typecheckError: 2, runtimeError: 0 },
    results: passing.results.map((r, i) => (i === 0 ? { ...r, status: "survived" } : r)),
  };

  const failures = verifyMutationReport("core", regressed, core.expected);
  assert.ok(
    failures.some(f => f.includes("previously killed clause") && f.includes(core.expected.killed[0])),
    "NC-6: surviving killed mutant must fail mutation gate",
  );

  // Exercise the actual `node scripts/mutate.mjs` CLI exit code with a stubbed lsq CLI!
  const mockLsqRoot = mkdtempSync(join(tmpdir(), "raft-nc6-"));
  try {
    mkdirSync(join(mockLsqRoot, "dist"), { recursive: true });
    writeFileSync(
      join(mockLsqRoot, "dist", "cli.js"),
      "process.stdout.write(process.env.MOCK_MUTATION_JSON || '');\n",
      "utf8",
    );
    const mutateScript = resolve("scripts/mutate.mjs");

    const failRun = spawnSync(process.execPath, [mutateScript, "core"], {
      encoding: "utf8",
      env: {
        ...process.env,
        LEMMASCRIPT_QUINT_ROOT: mockLsqRoot,
        MOCK_MUTATION_JSON: JSON.stringify(regressed),
      },
    });
    assert.notEqual(
      failRun.status,
      0,
      `NC-6: scripts/mutate.mjs CLI must exit non-zero on regressed report; stdout=${failRun.stdout}\nstderr=${failRun.stderr}`,
    );
    assert.match(failRun.stderr, /Mutation gate FAILED for suite 'core'/);

    const passRun = spawnSync(process.execPath, [mutateScript, "core"], {
      encoding: "utf8",
      env: {
        ...process.env,
        LEMMASCRIPT_QUINT_ROOT: mockLsqRoot,
        MOCK_MUTATION_JSON: JSON.stringify(passing),
      },
    });
    assert.equal(
      passRun.status,
      0,
      `NC-6: scripts/mutate.mjs CLI must exit 0 on clean report; stderr=${passRun.stderr}`,
    );
    assert.match(passRun.stdout, /Mutation gate passed for 'core'/);

    const unknownRun = spawnSync(process.execPath, [mutateScript, "nonexistent_suite"], {
      encoding: "utf8",
      env: { ...process.env, LEMMASCRIPT_QUINT_ROOT: mockLsqRoot },
    });
    assert.notEqual(unknownRun.status, 0, "NC-6: scripts/mutate.mjs must exit non-zero on unknown suite");
  } finally {
    rmSync(mockLsqRoot, { recursive: true, force: true });
  }
});
