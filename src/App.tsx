import { useEffect, useMemo, useRef, useState } from "react";
import { RaftCluster, type AEReq, type AEResp, type RVReq, type RVResp } from "./cluster";
import { LiveClusterDemo } from "./LiveClusterDemo";
import { logEntryEquals } from "./raft";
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
  const [mode, setMode] = useState<"walkthrough" | "live">("walkthrough");
  const [playbookIdx, setPlaybookIdx] = useState(0);
  // Start at step 1 so the cluster immediately shows an active state instead of empty slots.
  const [stepCount, setStepCount] = useState(1);
  const [disableFigure8Rule, setDisableFigure8Rule] = useState(false);
  const [playing, setPlaying] = useState(false);
  const [sandboxTick, setSandboxTick] = useState(0);
  const [sandboxCluster, setSandboxCluster] = useState<RaftCluster | null>(null);
  const storyListRef = useRef<HTMLDivElement | null>(null);
  const currentStepRef = useRef<HTMLButtonElement | null>(null);

  const playbook = PLAYBOOKS[playbookIdx];

  const cluster = useMemo(() => {
    if (sandboxCluster) return sandboxCluster;
    return buildCluster(playbookIdx, stepCount, disableFigure8Rule);
    // eslint-disable-next-line react-hooks/exhaustive-deps
  }, [playbookIdx, stepCount, disableFigure8Rule, sandboxCluster, sandboxTick]);

  // Auto-play beats through the active playbook
  useEffect(() => {
    if (!playing) return;
    if (stepCount >= playbook.steps.length) {
      setPlaying(false);
      return;
    }
    const timer = window.setTimeout(() => {
      setSandboxCluster(null);
      setStepCount(s => Math.min(s + 1, playbook.steps.length));
    }, 1350);
    return () => window.clearTimeout(timer);
  }, [playing, stepCount, playbook.steps.length]);

  // Keep the most recently executed step visible inside the story list without
  // scrolling the outer page viewport.
  useEffect(() => {
    if (mode !== "walkthrough") return;
    const container = storyListRef.current;
    const item = currentStepRef.current;
    if (!container || !item) return;
    const cRect = container.getBoundingClientRect();
    const iRect = item.getBoundingClientRect();
    const relTop = iRect.top - cRect.top + container.scrollTop;
    const relBottom = relTop + iRect.height;
    const viewTop = container.scrollTop;
    const viewBottom = viewTop + container.clientHeight;
    if (relTop < viewTop) {
      container.scrollTo({ top: Math.max(0, relTop - 8), behavior: "smooth" });
    } else if (relBottom > viewBottom) {
      container.scrollTo({ top: relBottom - container.clientHeight + 8, behavior: "smooth" });
    }
  }, [mode, stepCount, playbookIdx]);

  const inv = cluster.checkInvariants();

  const maxClusterTerm = Math.max(
    0,
    ...cluster.nodeIds.map(id => cluster.nodes.get(id)!.currentTerm),
  );
  const slotCount = Math.max(
    3,
    ...cluster.nodeIds.map(id => cluster.nodes.get(id)!.log.length),
  );

  function selectPlaybook(idx: number) {
    setPlaying(false);
    setSandboxCluster(null);
    setPlaybookIdx(idx);
    setStepCount(1);
    if (!PLAYBOOKS[idx].supportsFigure8Toggle) {
      setDisableFigure8Rule(false);
    }
  }

  function stepNext() {
    setPlaying(false);
    setSandboxCluster(null);
    setStepCount(s => Math.min(s + 1, playbook.steps.length));
  }

  function stepPrev() {
    setPlaying(false);
    setSandboxCluster(null);
    setStepCount(s => Math.max(0, s - 1));
  }

  function jumpToStep(count: number) {
    setPlaying(false);
    setSandboxCluster(null);
    setStepCount(count);
  }

  function toggleAutoPlay() {
    if (playing) {
      setPlaying(false);
      return;
    }
    setSandboxCluster(null);
    if (stepCount >= playbook.steps.length) {
      setStepCount(1);
    }
    setPlaying(true);
  }

  function reset() {
    setPlaying(false);
    setSandboxCluster(null);
    setStepCount(0);
  }

  function mutateSandbox(fn: (c: RaftCluster) => void) {
    setPlaying(false);
    const active = sandboxCluster ?? buildCluster(playbookIdx, stepCount, disableFigure8Rule);
    fn(active);
    setSandboxCluster(active);
    setSandboxTick(t => t + 1);
  }

  const rvReqs: RVReq[] = [...cluster.rvReqs.values()];
  const rvResps: RVResp[] = [...cluster.rvResps.values()];
  const aeReqs: AEReq[] = [...cluster.aeReqs.values()];
  const aeResps: AEResp[] = [...cluster.aeResps.values()];
  const totalRpcCount = rvReqs.length + rvResps.length + aeReqs.length + aeResps.length;

  return (
    <div className="app">
      <header className="topbar">
        <div className="brand">
          <div className="brand-mark" aria-hidden="true">R§5</div>
          <div>
            <h1>raft-lemmascript</h1>
            <p className="brand-sub">
              How unreliable servers agree on one log—and why a single missing rule silently erases committed data.
            </p>
          </div>
        </div>

        <nav className="mode-switch" aria-label="Demo Mode">
          <button
            className={mode === "walkthrough" ? "active" : ""}
            onClick={() => setMode("walkthrough")}
          >
            Why Raft Needs Its Rules
          </button>
          <button
            className={mode === "live" ? "active" : ""}
            onClick={() => {
              setPlaying(false);
              setMode("live");
            }}
          >
            Live KV Cluster
          </button>
        </nav>
      </header>

      {mode === "live" ? (
        <LiveClusterDemo />
      ) : (
        <>
          <section className="scenario-bar" aria-label="Walkthrough scenarios and playback">
            <div className="scenario-tabs">
              {PLAYBOOKS.map((pb, i) => (
                <button
                  key={pb.id}
                  className={i === playbookIdx ? "active" : ""}
                  onClick={() => selectPlaybook(i)}
                >
                  {pb.shortName}
                </button>
              ))}
            </div>

            <div className="playback">
              <button onClick={stepPrev} disabled={stepCount === 0 && !sandboxCluster}>
                ← Back
              </button>
              <button
                className="primary"
                onClick={stepNext}
                disabled={stepCount >= playbook.steps.length && !sandboxCluster}
              >
                Next Step →
              </button>
              <button onClick={toggleAutoPlay}>
                {playing ? "Pause" : "Auto-Play"}
              </button>
              <button className="subtle" onClick={reset}>
                Reset
              </button>
              <span className="step-counter">
                {sandboxCluster ? "sandbox" : `${stepCount}/${playbook.steps.length}`}
              </span>
            </div>
          </section>

          <section className="stakes-card">
            <div className="stakes-copy">
              <h2 className="stakes-title">{playbook.name}</h2>
              <p className="stakes-desc">{playbook.stakes}</p>
            </div>

            <div className="rule-box">
              {playbook.supportsFigure8Toggle ? (
                <button
                  className={`rule-toggle ${disableFigure8Rule ? "danger" : "safe"}`}
                  onClick={() => {
                    setSandboxCluster(null);
                    setDisableFigure8Rule(v => !v);
                  }}
                >
                  <span className="rule-dot" aria-hidden="true" />
                  {disableFigure8Rule
                    ? "Verified Rule: OFF (Buggy Mutant)"
                    : "Verified Rule: ON (Safe)"}
                </button>
              ) : (
                <span className="pill follower">{playbook.ruleLabel}</span>
              )}
              {playbook.ruleCode && <code className="rule-code">{playbook.ruleCode}</code>}
            </div>
          </section>

          <main className="walkthrough-grid">
            <section className="panel">
              <div className="panel-head">
                <h2>
                  3-Node Cluster Log {sandboxCluster ? "· Manual Sandbox" : ""}
                </h2>
                <span className="panel-sub">Quorum = 2 of 3 servers</span>
              </div>

              <div className="invariants-row" aria-label="Raft Figure 3 Safety Invariants">
                <div className={`inv-chip ${inv.electionSafety ? "pass" : "fail"}`}>
                  <span>Election Safety</span>
                  <span className="inv-state">{inv.electionSafety ? "OK" : "BROKEN"}</span>
                </div>
                <div className={`inv-chip ${inv.logMatching ? "pass" : "fail"}`}>
                  <span>Log Matching</span>
                  <span className="inv-state">{inv.logMatching ? "OK" : "BROKEN"}</span>
                </div>
                <div className={`inv-chip ${inv.leaderCompleteness ? "pass" : "fail"}`}>
                  <span>Leader Complete</span>
                  <span className="inv-state">{inv.leaderCompleteness ? "OK" : "BROKEN"}</span>
                </div>
                <div className={`inv-chip ${inv.stateMachineSafety ? "pass" : "fail"}`}>
                  <span>State Machine</span>
                  <span className="inv-state">{inv.stateMachineSafety ? "OK" : "BROKEN"}</span>
                </div>
              </div>

              {!inv.allOk && (
                <div className="callout fail">
                  <strong>Safety violated:</strong> {inv.conflictDetail}
                </div>
              )}

              {inv.allOk && !disableFigure8Rule && !sandboxCluster && playbook.id === "figure8" && stepCount === 5 && (
                <div className="callout warn">
                  <strong>Figure 8 danger zone:</strong> Old-term entry <code>(t1: A)</code> is now replicated on a
                  majority <code>{"{S1, S2}"}</code>, yet its term (1) ≠ current Term 3. Click{" "}
                  <strong>Next Step →</strong> to watch <code>canCommitIndex</code> refuse to commit it.
                </div>
              )}

              {inv.allOk && !disableFigure8Rule && !sandboxCluster && playbook.id === "figure8" && stepCount === 6 && (
                <div className="callout ok">
                  <strong>Figure 8 guard held:</strong> <code>canCommitIndex</code> refused to commit old-term{" "}
                  <code>(t1: A)</code> in Term 3 because <code>entry.term (1) !== currentTerm (3)</code>. Click{" "}
                  <strong>Next Step →</strong> to see why that refusal matters.
                </div>
              )}

              {inv.allOk && !disableFigure8Rule && !sandboxCluster && playbook.id === "figure8" && stepCount >= 7 && (
                <div className="callout ok">
                  <strong>Figure 8 guard saved the cluster:</strong> S3 legally took over in Term 4 and overwrote
                  uncommitted <code>(t1: A)</code> with <code>(t2: B)</code>—no committed data was lost. Try flipping{" "}
                  <strong>Verified Rule: OFF</strong> above to see what happens without it.
                </div>
              )}

              {inv.allOk && !disableFigure8Rule && sandboxCluster && inv.figure8Guarded && (
                <div className="callout ok">
                  <strong>Figure 8 guard active:</strong> An older-term entry is replicated on a majority, and{" "}
                  <code>canCommitIndex</code> keeps it uncommitted until a current-term entry commits.
                </div>
              )}

              <div className="log-matrix">
                <div className="matrix-header">
                  <span>Server</span>
                  <div
                    className="slot-headers"
                    style={{ gridTemplateColumns: `repeat(${slotCount}, minmax(0, 1fr))` }}
                  >
                    {Array.from({ length: slotCount }, (_, i) => (
                      <span key={i}>Log Index #{i + 1}</span>
                    ))}
                  </div>
                </div>

                {cluster.nodeIds.map(id => {
                  const n = cluster.nodes.get(id)!;
                  const isStaleLeader = n.role === "leader" && n.currentTerm < maxClusterTerm;
                  const laneClass = isStaleLeader ? "stale-leader" : n.role;

                  return (
                    <div key={id} className={`server-lane ${laneClass}`}>
                      <div className="server-info">
                        <div className="server-title">
                          <span>{id.toUpperCase()}</span>
                          <span className={`pill ${isStaleLeader ? "stale" : n.role}`}>
                            {isStaleLeader ? "stale leader" : n.role}
                          </span>
                        </div>
                        <div className="server-meta">
                          <span>term {n.currentTerm}</span>
                          <span>vote {n.votedFor || "—"}</span>
                          <span>commit #{n.commitIndex}</span>
                        </div>
                      </div>

                      <div
                        className="slot-row"
                        style={{ gridTemplateColumns: `repeat(${slotCount}, minmax(0, 1fr))` }}
                      >
                        {Array.from({ length: slotCount }, (_, idx) => {
                          const entry = n.log[idx];
                          if (!entry) {
                            return (
                              <div key={idx} className="log-slot empty">
                                —
                              </div>
                            );
                          }
                          const isCommitted = idx + 1 <= n.commitIndex;
                          const recorded = cluster.committedEntry.get(idx + 1);
                          const isConflict =
                            isCommitted &&
                            recorded !== undefined &&
                            !logEntryEquals(recorded, entry);

                          const cls = isConflict
                            ? "conflict"
                            : isCommitted
                              ? "committed"
                              : "uncommitted";

                          const cmdLabel =
                            entry.payload.tag === "command"
                              ? entry.payload.command
                              : entry.payload.tag === "noop"
                                ? "noop"
                                : "cfg";

                          return (
                            <div key={idx} className={`log-slot ${cls}`}>
                              <div className="slot-top">
                                <span className="slot-term">t{entry.term}</span>
                                <span className="slot-cmd">{cmdLabel}</span>
                              </div>
                              <span className="slot-tag">
                                {isConflict
                                  ? "conflict!"
                                  : isCommitted
                                    ? "committed"
                                    : "uncommitted"}
                              </span>
                            </div>
                          );
                        })}
                      </div>
                    </div>
                  );
                })}
              </div>

              <div className="legend">
                <span className="legend-item">
                  <span className="swatch" /> Uncommitted entry
                </span>
                <span className="legend-item">
                  <span className="swatch committed" /> Committed (durable)
                </span>
                <span className="legend-item">
                  <span className="swatch conflict" /> Conflicting committed entry (bug!)
                </span>
              </div>

              <details className="sandbox-details">
                <summary>
                  Manual controls &amp; replayable RPC bag ({totalRpcCount} recorded)
                </summary>
                <div className="sandbox-body">
                  {cluster.nodeIds.map(id => {
                    const n = cluster.nodes.get(id)!;
                    return (
                      <div key={id} className="sandbox-node-row">
                        <strong>{id.toUpperCase()}</strong>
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
                          + A
                        </button>
                        <button
                          disabled={n.role !== "leader"}
                          onClick={() => mutateSandbox(c => c.clientRequest(id, "B"))}
                        >
                          + B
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
                          Send AE
                        </button>
                        <button
                          disabled={n.role !== "leader"}
                          onClick={() => mutateSandbox(c => c.advanceCommit(id))}
                        >
                          Commit
                        </button>
                        <button onClick={() => mutateSandbox(c => c.restart(id))}>
                          Restart
                        </button>
                      </div>
                    );
                  })}

                  {totalRpcCount > 0 && (
                    <div className="rpc-queue">
                      {rvReqs.map((r, i) => (
                        <div key={`rvq-${i}`} className="rpc-row">
                          <span>
                            RVReq t{r.term} {r.from}→{r.to} (idx={r.lastLogIdx}, term={r.lastLogTerm})
                          </span>
                          <button onClick={() => mutateSandbox(c => c.deliverRequestVote(r))}>
                            Deliver
                          </button>
                        </div>
                      ))}
                      {rvResps.map((r, i) => (
                        <div key={`rvp-${i}`} className="rpc-row">
                          <span>
                            RVResp t{r.term} {r.from}→{r.to} ({r.granted ? "granted" : "denied"})
                          </span>
                          <button onClick={() => mutateSandbox(c => c.deliverVoteResponse(r))}>
                            Deliver
                          </button>
                        </div>
                      ))}
                      {aeReqs.map((r, i) => (
                        <div key={`aeq-${i}`} className="rpc-row">
                          <span>
                            AEReq t{r.term} {r.from}→{r.to} (prev={r.prevLogIdx}, n={r.entries.length}, lc={r.leaderCommit})
                          </span>
                          <button onClick={() => mutateSandbox(c => c.deliverAppendEntries(r))}>
                            Deliver
                          </button>
                        </div>
                      ))}
                      {aeResps.map((r, i) => (
                        <div key={`aep-${i}`} className="rpc-row">
                          <span>
                            AEResp t{r.term} {r.from}→{r.to} ({r.success ? `ok match=${r.matchIdx}` : "reject"})
                          </span>
                          <button onClick={() => mutateSandbox(c => c.deliverAppendResponse(r))}>
                            Deliver
                          </button>
                        </div>
                      ))}
                    </div>
                  )}
                </div>
              </details>
            </section>

            <section className="panel">
              <div className="panel-head">
                <h2>Step-by-Step Story</h2>
                <span className="panel-sub">Click any step to jump</span>
              </div>

              <div className="story-list" ref={storyListRef}>
                {playbook.steps.map((st, idx) => {
                  const isCurrent = !sandboxCluster && stepCount > 0 && idx === stepCount - 1;
                  const isDone = !sandboxCluster && idx < stepCount - 1;
                  const cls = isCurrent ? "current" : isDone ? "done" : "upcoming";
                  return (
                    <button
                      key={idx}
                      ref={isCurrent ? currentStepRef : undefined}
                      className={`story-step ${cls}`}
                      onClick={() => jumpToStep(idx + 1)}
                    >
                      <div className="story-head">
                        <span>
                          {idx + 1}. {st.title}
                        </span>
                        <span className="story-marker">
                          {isCurrent ? "CURRENT" : isDone ? "✓" : `#${idx + 1}`}
                        </span>
                      </div>
                      <div className="story-desc">{st.explanation}</div>
                      {st.contractTag && <span className="story-tag">{st.contractTag}</span>}
                    </button>
                  );
                })}
              </div>
            </section>
          </main>
        </>
      )}

      <footer className="footer">
        <span>
          Pure helpers, recovery equivalence &amp; DurabilityGate proved in Dafny (243 VCs, 0 axioms); bounded protocols
          simulated in Quint (4,600 traces); runtime tested via zero-reconstruction MBT (16,673 steps) &amp; 61 tests.
        </span>
        <span>
          Want real OS processes, disk <code>fsync</code> &amp; <code>SIGKILL</code>? Run{" "}
          <code>npm run demo:cluster</code> locally.
        </span>
      </footer>
    </div>
  );
}
