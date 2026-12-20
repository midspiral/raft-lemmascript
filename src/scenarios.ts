import type { RaftCluster } from "./cluster";

export interface PlaybookStep {
  title: string;
  explanation: string;
  contractTag?: string;
  run: (c: RaftCluster) => void;
}

export interface Playbook {
  id: string;
  name: string;
  subtitle: string;
  supportsFigure8Toggle?: boolean;
  steps: PlaybookStep[];
}

export const PLAYBOOKS: Playbook[] = [
  {
    id: "figure8",
    name: "Raft Figure 8 (§5.4.2)",
    subtitle:
      "The most famous subtle bug in Raft: a leader replicates an entry from an earlier term to a majority. Toggle the Figure 8 rule OFF to watch Leader Completeness & State Machine Safety break live.",
    supportsFigure8Toggle: true,
    steps: [
      {
        title: "Term 1: s1 wins election ({s1, s2})",
        explanation:
          "s1 times out to Term 1, requests votes, and wins a majority (2/3) with s2.",
        contractTag: "canGrantVote + isQuorum",
        run: c => {
          c.timeout("s1");
          c.deliverRequestVote({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 });
          c.deliverVoteResponse({ term: 1, from: "s2", to: "s1", granted: true });
        },
      },
      {
        title: "Term 1: s1 appends (t1: A) locally only",
        explanation:
          "Client submits command 'A' to s1. Before s1 can replicate it, s1 gets partitioned/crashes.",
        run: c => {
          c.clientRequest("s1", "A");
        },
      },
      {
        title: "Term 2: s3 wins election ({s3, s2}) & appends (t2: B)",
        explanation:
          "s3 reaches Term 2 and gets s2's vote (both have empty logs), then appends (t2: B) locally only.",
        contractTag: "isLogUpToDate",
        run: c => {
          c.timeout("s3");
          c.timeout("s3");
          c.deliverRequestVote({ term: 2, from: "s3", to: "s2", lastLogIdx: 0, lastLogTerm: 0 });
          c.deliverVoteResponse({ term: 2, from: "s2", to: "s3", granted: true });
          c.clientRequest("s3", "B");
        },
      },
      {
        title: "Term 3: s1 restarts & wins Term 3 ({s1, s2})",
        explanation:
          "s1 wakes up with log [(t1: A)], reaches Term 3, and wins s2's vote because [(t1: A)] is more up-to-date than s2's empty log.",
        contractTag: "canGrantVote",
        run: c => {
          c.restart("s1");
          c.timeout("s1");
          c.timeout("s1");
          c.deliverRequestVote({ term: 3, from: "s1", to: "s2", lastLogIdx: 1, lastLogTerm: 1 });
          c.deliverVoteResponse({ term: 3, from: "s2", to: "s1", granted: true });
        },
      },
      {
        title: "Term 3: s1 replicates old-term (t1: A) to s2 (MAJORITY!)",
        explanation:
          "s1 sends AppendEntries with (t1: A) to s2 and receives success. Index 1 is now replicated on {s1, s2} — a strict majority of 3!",
        contractTag: "canAcceptAppend + mergeLog",
        run: c => {
          const ae = c.sendAppendEntries("s1", "s2", 0);
          const resp = c.deliverAppendEntries(ae);
          c.deliverAppendResponse(resp);
        },
      },
      {
        title: "THE FIGURE 8 MOMENT: s1 attempts advanceCommit()",
        explanation:
          "Verified core refuses to commit (t1: A) because entry.term (1) !== currentTerm (3)! With the Figure 8 rule disabled, s1 ILLEGALLY commits (t1: A).",
        contractTag: "canCommitIndex[0.1]: log[idx-1].term === currentTerm",
        run: c => {
          c.advanceCommit("s1");
        },
      },
      {
        title: "Term 4: s3 restarts & wins Term 4 ({s3, s2})",
        explanation:
          "s3 has [(t2: B)], which outranks s2's [(t1: A)] because term 2 > term 1! s3 legally wins Term 4 — if s1 had committed (t1: A), Leader Completeness is ALREADY BROKEN!",
        contractTag: "LeaderCompletenessInv",
        run: c => {
          c.restart("s3");
          c.timeout("s3");
          c.timeout("s3");
          c.deliverRequestVote({ term: 4, from: "s3", to: "s2", lastLogIdx: 1, lastLogTerm: 2 });
          c.deliverVoteResponse({ term: 4, from: "s2", to: "s3", granted: true });
        },
      },
      {
        title: "Term 4: s3 appends (t4: C), overwrites s2, and commits index 2",
        explanation:
          "s3 overwrites s2's (t1: A) with [(t2: B), (t4: C)] and commits index 2 (current term 4!), safely committing (t2: B) indirectly. If (t1: A) was committed earlier, State Machine Safety explodes!",
        contractTag: "StateMachineSafetyInv",
        run: c => {
          c.clientRequest("s3", "C");
          const ae = c.sendAppendEntries("s3", "s2", 0);
          const resp = c.deliverAppendEntries(ae);
          c.deliverAppendResponse(resp);
          c.advanceCommit("s3");
        },
      },
    ],
  },
  {
    id: "reordered-ae",
    name: "Reordered AppendEntries (§5.3)",
    subtitle:
      "An older, shorter AppendEntries RPC arrives after a newer 2-entry RPC. `mergeLog` must preserve the longer matching suffix instead of truncating.",
    steps: [
      {
        title: "Term 1: s1 elected leader",
        explanation: "s1 wins election with vote from s2.",
        contractTag: "canGrantVote",
        run: c => {
          c.timeout("s1");
          c.deliverRequestVote({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 });
          c.deliverVoteResponse({ term: 1, from: "s2", to: "s1", granted: true });
        },
      },
      {
        title: "s1 appends (t1: A) and sends 1-entry RPC (delayed)",
        explanation: "RPC #1 carrying [(t1: A)] is placed in flight to s2, but delayed by the network.",
        run: c => {
          c.clientRequest("s1", "A");
          c.sendAppendEntries("s1", "s2", 0);
        },
      },
      {
        title: "s1 appends (t1: B) and 2-entry RPC arrives FIRST",
        explanation: "RPC #2 carrying [(t1: A), (t1: B)] overtakes RPC #1 and lands on s2 cleanly.",
        contractTag: "mergeLog",
        run: c => {
          c.clientRequest("s1", "B");
          const ae2 = c.sendAppendEntries("s1", "s2", 0);
          const resp = c.deliverAppendEntries(ae2);
          c.deliverAppendResponse(resp);
          c.advanceCommit("s1");
        },
      },
      {
        title: "Delayed 1-entry RPC #1 finally arrives at s2",
        explanation:
          "findFirstConflict(s2.log, 0, [(t1: A)]) returns 1 === entries.length, so mergeLog returns s2's full 2-entry log untouched!",
        contractTag: "findFirstConflict + mergeLog",
        run: c => {
          c.deliverAppendEntries({
            term: 1,
            from: "s1",
            to: "s2",
            prevLogIdx: 0,
            prevLogTerm: 0,
            entries: [{ term: 1, command: "A" }],
            leaderCommit: 0,
          });
        },
      },
    ],
  },
  {
    id: "stale-leader",
    name: "Stale Leader & Log Up-To-Date Fencing",
    subtitle:
      "A partitioned leader tries to replicate after a newer leader committed in Term 2, and a lagging node tries to win Term 3.",
    steps: [
      {
        title: "Term 1: s1 elected leader, appends (t1: A) locally",
        explanation: "s1 wins Term 1 from s2 and accepts client command 'A', then partitions.",
        run: c => {
          c.timeout("s1");
          c.deliverRequestVote({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 });
          c.deliverVoteResponse({ term: 1, from: "s2", to: "s1", granted: true });
          c.clientRequest("s1", "A");
        },
      },
      {
        title: "Term 2: s2 wins ({s2, s3}), appends (t2: B) & commits it",
        explanation: "s2 and s3 form a majority in Term 2, replicate (t2: B), and commit index 1.",
        contractTag: "computeCommitIndex",
        run: c => {
          c.timeout("s2");
          c.deliverRequestVote({ term: 2, from: "s2", to: "s3", lastLogIdx: 0, lastLogTerm: 0 });
          c.deliverVoteResponse({ term: 2, from: "s3", to: "s2", granted: true });
          c.clientRequest("s2", "B");
          const ae = c.sendAppendEntries("s2", "s3", 0);
          const resp = c.deliverAppendEntries(ae);
          c.deliverAppendResponse(resp);
          c.advanceCommit("s2");
        },
      },
      {
        title: "Stale Term-1 leader s1 tries AppendEntries -> REJECTED",
        explanation:
          "canAcceptAppend rejects s1's stale Term-1 AppendEntries, and the Term-2 reply forces s1 to step down to follower.",
        contractTag: "canAcceptAppend[0.0]: reqTerm >= currentTerm",
        run: c => {
          const staleAe = c.sendAppendEntries("s1", "s2", 0);
          const resp = c.deliverAppendEntries(staleAe);
          c.deliverAppendResponse(resp);
        },
      },
      {
        title: "Lagging s1 (log [(t1: A)]) campaigns in Term 3 -> DENIED",
        explanation:
          "s1 times out to Term 3, but both s2 and s3 reject its RequestVote because (t1, len 1) is less up-to-date than (t2, len 1)!",
        contractTag: "canGrantVote[0.2]: isLogUpToDate",
        run: c => {
          c.timeout("s1");
          c.deliverRequestVote({ term: 3, from: "s1", to: "s2", lastLogIdx: 1, lastLogTerm: 1 });
          c.deliverRequestVote({ term: 3, from: "s1", to: "s3", lastLogIdx: 1, lastLogTerm: 1 });
        },
      },
    ],
  },
];
