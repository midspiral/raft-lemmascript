import { execFileSync } from "node:child_process";
import { envWithLocalBins, resolveLsqCli } from "./tooling.mjs";

const env = envWithLocalBins();
const fns = process.argv[2] || "canGrantVote,canAcceptAppend,canCommitIndex,findFirstConflict,computeCommitIndex";
execFileSync(
  process.execPath,
  [
    resolveLsqCli(),
    "mutate",
    "src/raft.ts",
    "--spec=specs/raft.qnt",
    "--main=raft_abstract",
    "--invariant=RaftSafety",
    `--fn=${fns}`,
    "--max-samples=800",
    "--max-steps=25",
    "--seed=0x42",
  ],
  { stdio: "inherit", env },
);
