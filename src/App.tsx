import { useMemo, useState } from "react";
import { RaftCluster, type AEReq, type AEResp, type RVReq, type RVResp } from "./cluster";
import { LiveClusterDemo } from "./LiveClusterDemo";
import { PLAYBOOKS } from "./scenarios";

function buildCluster(playbookIdx: number, stepCount: number, disableFigure8Rule: boolean): RaftCluster {
  const c = new RaftCluster({ nodeIds: ["s1", "s2", "s3"], disableFigure8Rule });
  const pb = PLAYBOOKS[playbookIdx];
  for (let i = 0; i < stepCount && i < pb.steps.length; i++) {
    pb.steps[i].run(c);
  }
  return c;
}

export function App() {
  const [mode, setMode] = useState<"live" | "playbooks">("live");
  const [playbookIdx, setPlaybookIdx] = useState(0);
  const [stepCount, setStepCount] = useState(0);
  const [disableFigure8Rule, setDisableFigure8Rule] = useState(false);
  const [sandboxTick, setSandboxTick] = useState(0);
  const [sandboxCluster, setSandboxCluster] = useState<RaftCluster | null>(null);

  const playbook = PLAYBOOKS[playbookIdx];

  const cluster = useMemo(() => {
    if (sandboxCluster) return sandboxCluster;
    return buildCluster(playbookIdx, stepCount, disableFigure8Rule);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [playbookIdx, stepCount, disableFigure8Rule, sandboxCluster, sandboxTick]);

  const inv = cluster.checkInvariants();

  function selectPlaybook(idx: number) {
    setSandboxCluster(null);
    setPlaybookIdx(idx);
    setStepCount(0);
    if (!PLAYBOOKS[idx].supportsFigure8Toggle) {
      setDisableFigure8Rule(false);
    }
  }

  function stepNext() {
    setSandboxCluster(null);
    setStepCount(s => Math.min(s + 1, playbook.steps.length));
  }

  function stepPrev() {
    setSandboxCluster(null);
    setStepCount(s => Math.max(0, s - 1));
  }

  function runAll() {
    setSandboxCluster(null);
    setStepCount(playbook.steps.length);
  }

  function reset() {
    setSandboxCluster(null);
    setStepCount(0);
  }

  function mutateSandbox(fn: (c: RaftCluster) => void) {
    const active = sandboxCluster ?? buildCluster(playbookIdx, stepCount, disableFigure8Rule);
    fn(active);
    setSandboxCluster(active);
    setSandboxTick(t => t + 1);
  }

  const rvReqs: RVReq[] = [...cluster.rvReqs.values()];
  const rvResps: RVResp[] = [...cluster.rvResps.values()];
  const aeReqs: AEReq[] = [...cluster.aeReqs.values()];
  const aeResps: AEResp[] = [...cluster.aeResps.values()];

  return (
    <div className="app">
      <header className="hero">
        <div>
          <h1>raft-lemmascript</h1>
          <p>
            Verified Raft consensus in runnable TypeScript: unbounded §5/§6/§7 math proved in{" "}
            <strong>LemmaScript (Dafny)</strong>, checked against adversarial RPCs in{" "}
            <strong>Quint</strong>, mutation-tested for Figure 8 / §6 Split-Brain / §7 Snapshots,
            and running live below.
          </p>
        </div>
        <div className="badges">
          <span className="badge ok">107 Dafny VCs · 0 errors</span>
          <span className="badge ok">§5 + §6 + §7 Quint + MBT</span>
          <span className="badge ok">18/18 safety mutations killed</span>
        </div>
      </header>

      <nav className="mode-tabs" aria-label="Demo Mode">
        <button
          className={mode === "live" ? "active-tab" : ""}
          onClick={() => setMode("live")}
        >
          1. Live Replicated KV Cluster (Real RaftServer)
        </button>
        <button
          className={mode === "playbooks" ? "active-tab" : ""}
          onClick={() => setMode("playbooks")}
        >
          2. Protocol Proof Playbooks (Figure 8 Mutant Toggle)
        </button>
      </nav>

      {mode === "live" ? (
        <LiveClusterDemo />
      ) : (
        <>
          <section className="ribbon" aria-label="Raft Figure 3 Safety Invariants">
            <div className={`inv-card ${inv.electionSafety ? "pass" : "fail"}`}>
              <span className="inv-name">Election Safety</span>
              <span className={`inv-pill ${inv.electionSafety ? "pass" : "fail"}`}>
                {inv.electionSafety ? "Holds" : "Violated"}
              </span>
            </div>
            <div className={`inv-card ${inv.logMatching ? "pass" : "fail"}`}>
              <span className="inv-name">Log Matching</span>
              <span className={`inv-pill ${inv.logMatching ? "pass" : "fail"}`}>
                {inv.logMatching ? "Holds" : "Violated"}
              </span>
            </div>
            <div className={`inv-card ${inv.leaderCompleteness ? "pass" : "fail"}`}>
              <span className="inv-name">Leader Completeness</span>
              <span className={`inv-pill ${inv.leaderCompleteness ? "pass" : "fail"}`}>
                {inv.leaderCompleteness ? "Holds" : "Violated"}
              </span>
            </div>
            <div className={`inv-card ${inv.stateMachineSafety ? "pass" : "fail"}`}>
              <span className="inv-name">State Machine Safety</span>
              <span className={`inv-pill ${inv.stateMachineSafety ? "pass" : "fail"}`}>
                {inv.stateMachineSafety ? "Holds" : "Violated"}
              </span>
            </div>
          </section>

          {!inv.allOk && (
            <div className="alert-banner">
              <strong>SAFETY VIOLATION DETECTED:</strong> {inv.conflictDetail}
            </div>
          )}

          {inv.allOk && inv.figure8Guarded && !disableFigure8Rule && (
            <div className="alert-banner guarded">
              <strong>Figure 8 Guard Active:</strong> The verified <code>canCommitIndex</code> contract (
              <code>log[idx - 1].term === currentTerm</code>) prevented committing an old-term majority
              entry, keeping Leader Completeness and State Machine Safety intact.
            </div>
          )}

          <section className="controls">
            {PLAYBOOKS.map((pb, i) => (
              <button
                key={pb.id}
                className={i === playbookIdx ? "active-tab" : ""}
                onClick={() => selectPlaybook(i)}
              >
                {pb.name}
              </button>
            ))}

            <div style={{ flex: 1 }} />

            {playbook.supportsFigure8Toggle && (
              <button
                className={disableFigure8Rule ? "danger-toggle" : ""}
                onClick={() => {
                  setSandboxCluster(null);
                  setDisableFigure8Rule(v => !v);
                }}
              >
                {disableFigure8Rule
                  ? "Figure 8 Rule: OFF (Buggy Mutant)"
                  : "Figure 8 Rule: ON (Verified)"}
              </button>
            )}

            <button onClick={stepPrev} disabled={stepCount === 0 && !sandboxCluster}>
              Back
            </button>
            <button
              className="primary"
              onClick={stepNext}
              disabled={stepCount >= playbook.steps.length && !sandboxCluster}
            >
              Next Step ({Math.min(stepCount, playbook.steps.length)}/{playbook.steps.length})
            </button>
            <button onClick={runAll}>Run All</button>
            <button onClick={reset}>Reset</button>
          </section>

          <main className="grid-main">
            <section className="panel">
              <h2>
                Cluster State (3 Nodes · Quorum = 2)
                {sandboxCluster ? " · Manual Sandbox" : ""}
              </h2>
              <div className="nodes">
                {cluster.nodeIds.map(id => {
                  const n = cluster.nodes.get(id)!;
                  return (
                    <div key={id} className={`node-card ${n.role}`}>
                      <div className="node-top">
                        <div className="node-id">
                          <span>{id.toUpperCase()}</span>
                          <span className={`role-pill ${n.role}`}>{n.role}</span>
                        </div>
                        <div className="node-meta">
                          <span>term: <strong>{n.currentTerm}</strong></span>
                          <span>votedFor: <strong>{n.votedFor || "—"}</strong></span>
                          <span>commitIdx: <strong>{n.commitIndex}</strong></span>
                          {n.role === "leader" && (
                            <span>
                              match: [ {cluster.nodeIds.map(p => `${p}:${n.matchIndex.get(p) ?? 0}`).join(", ")} ]
                            </span>
                          )}
                        </div>
                      </div>

                      <div className="log-strip">
                        {n.log.length === 0 ? (
                          <span className="log-empty">empty log []</span>
                        ) : (
                          n.log.map((entry, idx) => {
                            const isCommitted = idx + 1 <= n.commitIndex;
                            return (
                              <div
                                key={idx}
                                className={`log-entry ${isCommitted ? "committed" : ""}`}
                                title={isCommitted ? "Committed entry" : "Uncommitted entry"}
                              >
                                <span className="log-idx">#{idx + 1}</span>
                                <span className="log-term">t{entry.term}</span>
                                <span className="log-cmd">{entry.command}</span>
                              </div>
                            );
                          })
                        )}
                      </div>

                      <div className="node-actions">
                        <button
                          disabled={n.role === "leader"}
                          onClick={() => mutateSandbox(c => c.timeout(id))}
                        >
                          Timeout
                        </button>
                        <button
                          disabled={n.role !== "leader"}
                          onClick={() => mutateSandbox(c => c.clientRequest(id, "A"))}
                        >
                          + Cmd A
                        </button>
                        <button
                          disabled={n.role !== "leader"}
                          onClick={() => mutateSandbox(c => c.clientRequest(id, "B"))}
                        >
                          + Cmd B
                        </button>
                        <button
                          disabled={n.role !== "leader"}
                          onClick={() =>
                            mutateSandbox(c => {
                              for (const peer of c.nodeIds) {
                                if (peer !== id) c.sendAppendEntries(id, peer, 0);
                              }
                            })
                          }
                        >
                          Broadcast AE
                        </button>
                        <button
                          disabled={n.role !== "leader"}
                          onClick={() => mutateSandbox(c => c.advanceCommit(id))}
                        >
                          Advance Commit
                        </button>
                        <button onClick={() => mutateSandbox(c => c.restart(id))}>
                          Restart
                        </button>
                      </div>
                    </div>
                  );
                })}
              </div>

              <div className="rpc-list">
                {rvReqs.map((r, i) => (
                  <div key={`rvq-${i}`} className="rpc-item">
                    <span>
                      <code>RVReq</code> t{r.term} {r.from} → {r.to} (lastIdx={r.lastLogIdx}, lastTerm={r.lastLogTerm})
                    </span>
                    <button onClick={() => mutateSandbox(c => c.deliverRequestVote(r))}>Deliver</button>
                  </div>
                ))}
                {rvResps.map((r, i) => (
                  <div key={`rvp-${i}`} className="rpc-item">
                    <span>
                      <code>RVResp</code> t{r.term} {r.from} → {r.to} ({r.granted ? "GRANTED" : "DENIED"})
                    </span>
                    <button onClick={() => mutateSandbox(c => c.deliverVoteResponse(r))}>Deliver</button>
                  </div>
                ))}
                {aeReqs.map((r, i) => (
                  <div key={`aeq-${i}`} className="rpc-item">
                    <span>
                      <code>AEReq</code> t{r.term} {r.from} → {r.to} (prev={r.prevLogIdx}, n={r.entries.length}, lc={r.leaderCommit})
                    </span>
                    <button onClick={() => mutateSandbox(c => c.deliverAppendEntries(r))}>Deliver</button>
                  </div>
                ))}
                {aeResps.map((r, i) => (
                  <div key={`aep-${i}`} className="rpc-item">
                    <span>
                      <code>AEResp</code> t{r.term} {r.from} → {r.to} ({r.success ? `ok match=${r.matchIdx}` : "reject"})
                    </span>
                    <button onClick={() => mutateSandbox(c => c.deliverAppendResponse(r))}>Deliver</button>
                  </div>
                ))}
              </div>
            </section>

            <section className="panel">
              <h2>{playbook.name}</h2>
              <p style={{ marginTop: 0, color: "var(--muted)", fontSize: "0.86rem" }}>
                {playbook.subtitle}
              </p>
              <div className="playbook-steps">
                {playbook.steps.map((st, idx) => {
                  const cls =
                    idx < stepCount ? "done" : idx === stepCount ? "current" : "";
                  return (
                    <div key={idx} className={`step-item ${cls}`}>
                      <div className="step-title">
                        {idx + 1}. {st.title}
                      </div>
                      <div className="step-desc">{st.explanation}</div>
                      {st.contractTag && <span className="contract-chip">{st.contractTag}</span>}
                    </div>
                  );
                })}
              </div>
            </section>
          </main>
        </>
      )}
    </div>
  );
}
