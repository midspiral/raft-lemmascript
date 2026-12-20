import { execFileSync } from "node:child_process";
import { envWithLocalBins, resolveLsqCli } from "./tooling.mjs";

const env = envWithLocalBins();
const lsq = resolveLsqCli();

function runMutate(spec, main, invariant, fns, maxSamples, maxSteps) {
  execFileSync(
    process.execPath,
    [
      lsq,
      "mutate",
      "src/raft.ts",
      `--spec=${spec}`,
      `--main=${main}`,
      `--invariant=${invariant}`,
      `--fn=${fns}`,
      `--max-samples=${maxSamples}`,
      `--max-steps=${maxSteps}`,
      "--seed=0x42",
    ],
    { stdio: "inherit", env },
  );
}

const only = process.argv[2];
if (!only || only === "core") {
  runMutate(
    "specs/raft.qnt",
    "raft_abstract",
    "RaftSafety",
    "canGrantVote,canAcceptAppend,canCommitIndex,findFirstConflict,computeCommitIndex",
    800,
    25,
  );
}
if (!only || only === "snapshot") {
  runMutate(
    "specs/raft_snapshot.qnt",
    "raft_snapshot",
    "SnapshotSafety",
    "canCompactLog,canAcceptSnapshot",
    300,
    30,
  );
}
if (!only || only === "membership") {
  runMutate(
    "specs/raft_membership.qnt",
    "raft_membership",
    "MembershipSafety",
    "isJointQuorum,canCommitJointIndex",
    400,
    30,
  );
}
