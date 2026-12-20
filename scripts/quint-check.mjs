import { execFileSync } from "node:child_process";
import { envWithLocalBins } from "./tooling.mjs";

const env = envWithLocalBins();

execFileSync(process.execPath, ["scripts/verify.mjs", "quint"], { stdio: "inherit", env });

// 1. Core Raft (§5): Level 0 (raft_abstract) + Level 1 (raft)
execFileSync("quint", ["typecheck", "specs/raft.qnt"], { stdio: "inherit", env });
execFileSync(
  "quint",
  ["test", "specs/raft.qnt", "--main=raft", "--backend=typescript", "--max-samples=20"],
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

// 2. Log Compaction & InstallSnapshot (§7)
execFileSync("quint", ["typecheck", "specs/raft_snapshot.qnt"], { stdio: "inherit", env });
execFileSync(
  "quint",
  ["test", "specs/raft_snapshot.qnt", "--main=raft_snapshot", "--backend=typescript", "--max-samples=20"],
  { stdio: "inherit", env },
);
execFileSync(
  "quint",
  [
    "run",
    "specs/raft_snapshot.qnt",
    "--main=raft_snapshot",
    "--backend=typescript",
    "--invariant=SnapshotSafety",
    "--witnesses",
    "compactedWitness",
    "installedSnapshotWitness",
    "snapshotRetainedSuffixWitness",
    "--max-samples=600",
    "--max-steps=30",
    "--seed=0x42",
    "--verbosity=1",
  ],
  { stdio: "inherit", env },
);

// 3. Joint-Consensus Dynamic Membership (§6)
execFileSync("quint", ["typecheck", "specs/raft_membership.qnt"], { stdio: "inherit", env });
execFileSync(
  "quint",
  ["test", "specs/raft_membership.qnt", "--main=raft_membership", "--backend=typescript", "--max-samples=20"],
  { stdio: "inherit", env },
);
execFileSync(
  "quint",
  [
    "run",
    "specs/raft_membership.qnt",
    "--main=raft_membership",
    "--backend=typescript",
    "--invariant=MembershipSafety",
    "--witnesses",
    "jointEnteredWitness",
    "newConfigCommittedWitness",
    "newClusterLeaderWitness",
    "--max-samples=600",
    "--max-steps=30",
    "--seed=0x42",
    "--verbosity=1",
  ],
  { stdio: "inherit", env },
);
