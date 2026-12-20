import { execFileSync } from "node:child_process";
import { envWithLocalBins } from "./tooling.mjs";

const env = envWithLocalBins();

execFileSync(process.execPath, ["scripts/verify.mjs", "quint"], { stdio: "inherit", env });
execFileSync("quint", ["typecheck", "specs/raft.qnt"], { stdio: "inherit", env });
execFileSync(
  "quint",
  [
    "test",
    "specs/raft.qnt",
    "--main=raft",
    "--backend=typescript",
    "--max-samples=20",
  ],
  { stdio: "inherit", env },
);
execFileSync(
  "quint",
  [
    "run",
    "specs/raft.qnt",
    "--main=raft_abstract",
    "--backend=typescript",
    "--invariant=RaftSafety",
    "--witnesses",
    "figure8GuardedWitness",
    "--max-samples=1000",
    "--max-steps=25",
    "--seed=0x42",
    "--verbosity=1",
  ],
  { stdio: "inherit", env },
);
execFileSync(
  "quint",
  [
    "run",
    "specs/raft.qnt",
    "--main=raft",
    "--backend=typescript",
    "--invariant=RaftSafety",
    "--witnesses",
    "electedLeaderWitness",
    "committedEntryWitness",
    "conflictOverwriteWitness",
    "staleLeaderRejectedWitness",
    "reorderedAppendWitness",
    "figure8GuardedWitness",
    "--max-samples=1000",
    "--max-steps=45",
    "--seed=0x42",
    "--verbosity=1",
  ],
  { stdio: "inherit", env },
);
