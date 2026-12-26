import { execFileSync } from "node:child_process";
import { envWithLocalBins } from "./tooling.mjs";

const env = envWithLocalBins();

// Strip ANSI escape codes when parsing Quint's observation summary.
function stripAnsi(s) {
  return s.replace(/\x1b\[[0-9;]*m/g, "");
}

function runSimulation({ spec, main, invariant, expectedObservations, maxSamples, maxSteps }) {
  console.log(`\nRunning ${spec} (${main}): ${maxSamples} samples x ${maxSteps} steps...`);
  const out = execFileSync(
    "quint",
    [
      "run",
      spec,
      `--main=${main}`,
      "--backend=typescript",
      `--invariant=${invariant}`,
      `--max-samples=${maxSamples}`,
      `--max-steps=${maxSteps}`,
      "--seed=0x42",
      "--verbosity=2",
    ],
    { encoding: "utf8", env, maxBuffer: 64 * 1024 * 1024 },
  );

  const clean = stripAnsi(out);
  const summaryStart = clean.indexOf("[ok]");
  if (summaryStart >= 0) {
    console.log(clean.slice(summaryStart).trim());
  } else {
    console.log(clean.trim());
  }

  // Enforce non-vacuity: every declared observation must fire in >= 1 trace!
  for (const obs of expectedObservations) {
    const match = clean.match(new RegExp(`\\b${obs} was observed in (\\d+) trace\\(s\\)`));
    if (!match || Number(match[1]) <= 0) {
      throw new Error(
        `Non-vacuity check failed for ${spec} (${main}): observation '${obs}' was not reached in any trace!`,
      );
    }
  }
}

execFileSync(process.execPath, ["scripts/verify.mjs", "quint"], { stdio: "inherit", env });

// 1. Core Raft (§5): Level 0 (raft_abstract) + Level 1 (raft)
execFileSync("quint", ["typecheck", "specs/raft.qnt"], { stdio: "inherit", env });
execFileSync(
  "quint",
  ["test", "specs/raft.qnt", "--main=raft", "--backend=typescript", "--max-samples=20"],
  { stdio: "inherit", env },
);
runSimulation({
  spec: "specs/raft.qnt",
  main: "raft_abstract",
  invariant: "RaftSafety",
  expectedObservations: ["figure8GuardedObs"],
  maxSamples: 1000,
  maxSteps: 25,
});
runSimulation({
  spec: "specs/raft.qnt",
  main: "raft",
  invariant: "RaftSafety",
  expectedObservations: [
    "electedLeaderObs",
    "committedEntryObs",
    "conflictOverwriteObs",
    "staleLeaderRejectedObs",
    "reorderedAppendObs",
    "figure8GuardedObs",
  ],
  maxSamples: 1000,
  maxSteps: 45,
});

// 2. Log Compaction & InstallSnapshot (§7)
execFileSync("quint", ["typecheck", "specs/raft_snapshot.qnt"], { stdio: "inherit", env });
execFileSync(
  "quint",
  ["test", "specs/raft_snapshot.qnt", "--main=raft_snapshot", "--backend=typescript", "--max-samples=20"],
  { stdio: "inherit", env },
);
runSimulation({
  spec: "specs/raft_snapshot.qnt",
  main: "raft_snapshot",
  invariant: "SnapshotSafety",
  expectedObservations: [
    "compactedObs",
    "installedSnapshotObs",
    "snapshotRetainedSuffixObs",
  ],
  maxSamples: 600,
  maxSteps: 30,
});

// 3. Joint-Consensus Dynamic Membership (§6): 3-node swap + 3-to-5 expansion
execFileSync("quint", ["typecheck", "specs/raft_membership.qnt"], { stdio: "inherit", env });
execFileSync(
  "quint",
  ["test", "specs/raft_membership.qnt", "--main=raft_membership", "--backend=typescript", "--max-samples=20"],
  { stdio: "inherit", env },
);
runSimulation({
  spec: "specs/raft_membership.qnt",
  main: "raft_membership",
  invariant: "MembershipSafety",
  expectedObservations: [
    "jointEnteredObs",
    "jointElectionObs",
    "newConfigCommittedObs",
    "newClusterLeaderObs",
  ],
  maxSamples: 600,
  maxSteps: 30,
});
execFileSync(
  "quint",
  ["test", "specs/raft_membership.qnt", "--main=raft_expansion", "--backend=typescript", "--max-samples=20"],
  { stdio: "inherit", env },
);
runSimulation({
  spec: "specs/raft_membership.qnt",
  main: "raft_expansion",
  invariant: "ExpansionSafety",
  expectedObservations: [
    "jointEnteredObs",
    "jointElectionObs",
    "newConfigCommittedObs",
    "expandedLeaderObs",
  ],
  maxSamples: 600,
  maxSteps: 30,
});

// 4. Integrated Spec (Replication + DurabilityGate + Crashes/Ambiguous Persist + Compaction + Membership + Apply/Client Ack)
execFileSync("quint", ["typecheck", "specs/raft_integrated.qnt"], { stdio: "inherit", env });
execFileSync(
  "quint",
  ["test", "specs/raft_integrated.qnt", "--main=raft_integrated", "--backend=typescript", "--max-samples=10"],
  { stdio: "inherit", env },
);
runSimulation({
  spec: "specs/raft_integrated.qnt",
  main: "raft_integrated",
  invariant: "IntegratedSafety",
  expectedObservations: [
    "persistFailKeepOldObs",
    "ambiguousPersistRecoverNewObs",
    "crashBeforeConfirmObs",
    "immediateHeartbeatCommitObs",
    "compactAfterApplyObs",
    "installSnapshotOnJoinerBeforeConfigObs",
    "joinerRefusesEmptyCompactObs",
    "reconfigCompleteObs",
    "noopRecoversPriorCommitObs",
    "batchApplyWithNoOpObs",
    "clientAckObs",
  ],
  maxSamples: 800,
  maxSteps: 80,
});
