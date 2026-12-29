import { execFileSync } from "node:child_process";
import { realpathSync } from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { envWithLocalBins, resolveLsqCli } from "./tooling.mjs";

export const MUTATION_SUITES = {
  core: {
    spec: "specs/raft.qnt",
    main: "raft_abstract",
    invariant: "RaftSafety",
    fns: "canGrantVote,canAcceptAppend,canCommitIndex,findFirstConflict,computeCommitIndex",
    maxSamples: 800,
    maxSteps: 25,
    expected: {
      killed: [
        "canGrantVote[0.0]",
        "canGrantVote[0.1]",
        "canGrantVote[0.2]",
        "canAcceptAppend[0.0]",
        "canAcceptAppend[0.1]",
        "findFirstConflict[2]",
        "canCommitIndex[0.1]",
        "canCommitIndex[0.2]",
        "computeCommitIndex[2]",
      ],
      // - findFirstConflict[3] (no early stop before real conflict/end, §5.3) survives in
      //   raft_abstract because atomic replicate always sends the leader's full suffix
      //   (no out-of-order shorter AppendEntries); §5.3 reordered-append preservation is
      //   checked directly by reorderedAppendNoTruncationTest and mergeLog unit tests.
      allowedSurvived: ["canCommitIndex[0.0]", "computeCommitIndex[3]", "findFirstConflict[3]"],
      allowedEmitError: [],
      allowedTypecheckError: [
        "findFirstConflict[0]",
        "findFirstConflict[1]",
        "computeCommitIndex[0]",
        "computeCommitIndex[1]",
      ],
    },
  },
  snapshot: {
    spec: "specs/raft_snapshot.qnt",
    main: "raft_snapshot",
    invariant: "SnapshotSafety",
    fns: "canCompactLog,canAcceptSnapshot",
    maxSamples: 300,
    maxSteps: 30,
    expected: {
      killed: [
        "canCompactLog[0.0]",
        "canCompactLog[0.2]",
        "canCompactLog[0.3]",
        "canAcceptSnapshot[0.0]",
        "canAcceptSnapshot[0.2]",
      ],
      // Redundant / defense-in-depth guards in fixed-membership raft_snapshot:
      // - canCompactLog[0.1] (`compactTo <= commitIndex`) is implied by [0.2] (`compactTo <= lastApplied`) + precondition `lastApplied <= commitIndex`.
      // - canAcceptSnapshot[0.1] (`lastIncludedIndex > snapshotIndex`) is implied by [0.2] (`lastIncludedIndex > commitIndex`) + precondition `commitIndex >= snapshotIndex`.
      // - canCompactLog[0.4] (`hasValidConfigAfterPrefix`) drops the `model_lastConfigOffsetInPrefix` parameter from `canCompactLog_valid` (caught at typecheck) and is tested directly in NC-5a.
      // - canAcceptSnapshot[0.3] (`isValidVotingConfig`) guards non-voting joiner / invalid-config snapshots (tested directly in NC-5a).
      allowedSurvived: [
        "canCompactLog[0.1]",
        "canAcceptSnapshot[0.1]",
        "canAcceptSnapshot[0.3]",
      ],
      allowedEmitError: [],
      allowedTypecheckError: ["canCompactLog[0.4]"],
    },
  },
  membership: {
    spec: "specs/raft_membership.qnt",
    main: "raft_membership",
    invariant: "MembershipSafety",
    fns: "isJointQuorum,canCommitJointIndex",
    maxSamples: 800,
    maxSteps: 30,
    expected: {
      killed: [
        "isJointQuorum[0.0]",
        "isJointQuorum[0.1]",
        "canCommitJointIndex[0.1]",
        "canCommitJointIndex[0.2]",
      ],
      allowedSurvived: ["canCommitJointIndex[0.0]"],
      allowedEmitError: [],
      allowedTypecheckError: [],
    },
  },
};

function firstErrorLine(detail) {
  if (!detail) return "";
  const lines = String(detail)
    .split(/\r?\n/)
    .map(l => l.trim())
    .filter(Boolean);
  const preferred = lines.find(l => /(?:^error:|Error\b|QNT\d+)/i.test(l)) ?? lines[0] ?? "";
  return preferred.length > 120 ? preferred.slice(0, 117) + "..." : preferred;
}

export function formatMutationReport(report) {
  const lines = [];
  lines.push(
    `Contract mutation report (${path.basename(report.sourceFile)} vs ${path.basename(report.specFile)} / ${report.invariant}):`,
  );
  for (const r of report.results ?? []) {
    const tag = String(r.status).padEnd(15);
    const label = r.clauseLabel ?? `${r.fn}[${r.clauseIndex}]`;
    const extra = r.counterexampleSteps
      ? ` (${r.counterexampleSteps}-state counterexample)`
      : r.detail &&
          (r.status === "emit-error" || r.status === "typecheck-error" || r.status === "runtime-error")
        ? ` — ${firstErrorLine(r.detail)}`
        : "";
    lines.push(`  [${tag}] ${label}  ${r.clausePreview}${extra}  (${r.durationMs}ms)`);
  }
  const s = report.summary ?? {};
  lines.push(
    `Summary: ${s.total} clauses tested — ${s.killed} killed, ${s.survived} survived, ${s.emitError} emit-error, ${s.typecheckError} typecheck-error, ${s.runtimeError} runtime-error`,
  );
  return lines.join("\n");
}

/**
 * Enforces mutation-suite expectations so CI fails on regressions:
 *   - baseline must pass,
 *   - zero runtime errors permitted,
 *   - every previously killed clause must remain killed,
 *   - no unexpected surviving, emit-error, or typecheck-error clauses may appear,
 *   - every expected clause must still be present in the report.
 */
export function verifyMutationReport(suiteName, report, expected) {
  const failures = [];
  if (!report || !report.baselineOk) {
    failures.push(`[${suiteName}] baseline check failed: ${report?.baselineError ?? "unknown error"}`);
    return failures;
  }

  const results = Array.isArray(report.results) ? report.results : [];
  const byLabel = new Map();
  for (const r of results) {
    const label = r.clauseLabel ?? `${r.fn}[${r.clauseIndex}]`;
    if (byLabel.has(label)) {
      failures.push(`[${suiteName}] duplicate clause label '${label}'`);
    }
    byLabel.set(label, r);
  }

  const allowedSurvived = new Set(expected.allowedSurvived ?? []);
  const allowedEmitError = new Set(expected.allowedEmitError ?? []);
  const allowedTypecheckError = new Set(expected.allowedTypecheckError ?? []);
  const allExpectedLabels = [
    ...expected.killed,
    ...(expected.allowedSurvived ?? []),
    ...(expected.allowedEmitError ?? []),
    ...(expected.allowedTypecheckError ?? []),
  ];

  for (const label of allExpectedLabels) {
    if (!byLabel.has(label)) {
      failures.push(`[${suiteName}] expected clause '${label}' is missing from mutation report`);
    }
  }

  for (const label of expected.killed) {
    const r = byLabel.get(label);
    if (r && r.status !== "killed") {
      failures.push(`[${suiteName}] regression: previously killed clause '${label}' is now '${r.status}'`);
    }
  }

  for (const [label, r] of byLabel.entries()) {
    if (r.status === "runtime-error") {
      failures.push(
        `[${suiteName}] unexpected runtime-error on '${label}': ${firstErrorLine(r.detail) || "no detail"}`,
      );
    } else if (r.status === "emit-error" && !allowedEmitError.has(label)) {
      failures.push(
        `[${suiteName}] unexpected emit-error on '${label}': ${firstErrorLine(r.detail) || "no detail"}`,
      );
    } else if (r.status === "typecheck-error" && !allowedTypecheckError.has(label)) {
      failures.push(
        `[${suiteName}] unexpected typecheck-error on '${label}': ${firstErrorLine(r.detail) || "no detail"}`,
      );
    } else if (r.status === "survived" && !allowedSurvived.has(label)) {
      failures.push(`[${suiteName}] unexpected surviving mutant '${label}'`);
    } else if (
      r.status !== "killed" &&
      r.status !== "survived" &&
      r.status !== "emit-error" &&
      r.status !== "typecheck-error"
    ) {
      failures.push(`[${suiteName}] unknown mutant status '${r.status}' on '${label}'`);
    }
  }

  if ((report.summary?.runtimeError ?? 0) > 0 && !failures.some(f => f.includes("runtime-error"))) {
    failures.push(`[${suiteName}] summary reported ${report.summary.runtimeError} runtime-error(s)`);
  }

  return failures;
}

function runSuite(suiteName, cfg, env, lsq) {
  const stdout = execFileSync(
    process.execPath,
    [
      lsq,
      "mutate",
      "src/raft.ts",
      `--spec=${cfg.spec}`,
      `--main=${cfg.main}`,
      `--invariant=${cfg.invariant}`,
      `--fn=${cfg.fns}`,
      `--max-samples=${cfg.maxSamples}`,
      `--max-steps=${cfg.maxSteps}`,
      "--seed=0x42",
      "--json",
    ],
    { encoding: "utf8", env, maxBuffer: 20 * 1024 * 1024 },
  );

  const report = JSON.parse(stdout);
  console.log(formatMutationReport(report));
  const failures = verifyMutationReport(suiteName, report, cfg.expected);
  if (failures.length > 0) {
    console.error(`\nMutation gate FAILED for suite '${suiteName}':`);
    for (const f of failures) console.error(`  - ${f}`);
    return false;
  }
  console.log(
    `ok   Mutation gate passed for '${suiteName}' (${report.summary.killed}/${cfg.expected.killed.length} required kills verified, 0 unexpected errors/survivors).\n`,
  );
  return true;
}

function isMainModule() {
  if (!process.argv[1]) return false;
  try {
    return realpathSync(process.argv[1]) === realpathSync(fileURLToPath(import.meta.url));
  } catch {
    return path.resolve(process.argv[1]) === path.resolve(fileURLToPath(import.meta.url));
  }
}

if (isMainModule()) {
  const env = envWithLocalBins();
  const lsq = resolveLsqCli();
  const only = process.argv[2];

  const suiteNames = only ? [only] : Object.keys(MUTATION_SUITES);
  for (const name of suiteNames) {
    if (!Object.prototype.hasOwnProperty.call(MUTATION_SUITES, name)) {
      console.error(`Unknown mutation suite '${name}'. Expected one of: ${Object.keys(MUTATION_SUITES).join(", ")}`);
      process.exit(1);
    }
  }

  let allOk = true;
  for (const name of suiteNames) {
    if (!runSuite(name, MUTATION_SUITES[name], env, lsq)) {
      allOk = false;
    }
  }
  if (!allOk) process.exit(1);
}
