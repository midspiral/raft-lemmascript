import { execFileSync } from "node:child_process";
import { envWithLocalBins, resolveLscCli, resolveLsqCli } from "./tooling.mjs";

const backend = process.argv[2] || "dafny";
const env = envWithLocalBins();

if (backend === "quint") {
  execFileSync(process.execPath, [resolveLsqCli(), "check", "src/raft.ts"], {
    stdio: "inherit",
    env,
  });
} else if (backend === "quint-verify") {
  execFileSync(
    process.execPath,
    [
      resolveLsqCli(),
      "verify",
      "specs/raft.qnt",
      "--main=raft_exhaustive",
      "--invariant=RaftSafety",
      "--verifier=tlc",
    ],
    { stdio: "inherit", env },
  );
} else {
  execFileSync(process.execPath, [resolveLscCli(), "check", "--backend=" + backend, "src/raft.ts"], {
    stdio: "inherit",
    env,
  });
}
