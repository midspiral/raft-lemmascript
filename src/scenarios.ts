import type { RaftCluster } from "./cluster";
import { commandEntry } from "./codec";

export interface PlaybookStep {
  title: string;
  explanation: string;
  contractTag?: string;
  run: (c: RaftCluster) => void;
}

export interface Playbook {
  id: string;
  shortName: string;
  name: string;
  stakes: string;
  ruleLabel?: string;
  ruleCode?: string;
  supportsFigure8Toggle?: boolean;
  steps: PlaybookStep[];
}

export const PLAYBOOKS: Playbook[] = [
  {
    id: "figure8",
    shortName: "1. Figure 8 Commit Bug",
    name: "Raft Figure 8: Why leaders cannot commit old-term entries (§5.4.2)",
    stakes:
      "A leader replicates an entry from an earlier term onto a majority of servers. Intuitively it looks safe to commit—turn the verified rule OFF to watch already-committed data get silently erased.",
    ruleLabel: "Current-term commit guard",
    ruleCode: "log[idx - 1].term === currentTerm",
    supportsFigure8Toggle: true,
    steps: [
      {
        title: "Term 1: S1 wins election with S2's vote",
        explanation:
          "S1 starts an election in Term 1, receives S2's vote (2/3 majority), and becomes leader.",
        contractTag: "canGrantVote · isQuorum",
        run: c => {
          c.timeout("s1");
          c.deliverRequestVote({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 });
          c.deliverVoteResponse({ term: 1, from: "s2", to: "s1", granted: true });
        },
      },
      {
        title: "Term 1: S1 appends (t1: A), then crashes before replicating",
        explanation:
          "A client writes command A to S1 at index #1. Before S1 can send it to anyone else, S1 goes offline.",
        run: c => {
          c.clientRequest("s1", "A");
        },
      },
      {
        title: "Term 2: S3 wins election and appends (t2: B) locally",
        explanation:
          "S3 reaches Term 2, wins S2's vote (both logs are empty), and appends command B at index #1—also without replicating it yet.",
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
        title: "Term 3: S1 recovers and wins leadership from S2",
        explanation:
          "S1 restarts with log [(t1: A)] and campaigns in Term 3. S2 grants its vote because S1's log is ahead of S2's empty log.",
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
        title: "Term 3: S1 replicates old entry (t1: A) to S2 — now on a majority",
        explanation:
          "S2 accepts (t1: A) at index #1. Even though {S1, S2} is a majority of 3, that entry was written in Term 1, not the current Term 3.",
        contractTag: "canAcceptAppend · mergeLog",
        run: c => {
          const ae = c.sendAppendEntries("s1", "s2", 0);
          const resp = c.deliverAppendEntries(ae);
          c.deliverAppendResponse(resp);
        },
      },
      {
        title: "The Figure 8 moment: S1 tries to commit index #1",
        explanation:
          "With the verified rule ON, S1 refuses to commit (t1: A) because term 1 ≠ currentTerm 3. Flip the rule OFF and S1 illegally commits (t1: A).",
        contractTag: "canCommitIndex",
        run: c => {
          c.advanceCommit("s1");
        },
      },
      {
        title: "Term 4: S3 recovers and legally wins leadership from S2",
        explanation:
          "S3's log [(t2: B)] has a higher last term than S2's [(t1: A)] (2 > 1), so S2 MUST vote for S3. If S1 committed (t1: A) in Step 6, Leader Completeness is already broken.",
        contractTag: "Leader Completeness",
        run: c => {
          c.restart("s3");
          c.timeout("s3");
          c.timeout("s3");
          c.deliverRequestVote({ term: 4, from: "s3", to: "s2", lastLogIdx: 1, lastLogTerm: 2 });
          c.deliverVoteResponse({ term: 4, from: "s2", to: "s3", granted: true });
        },
      },
      {
        title: "Term 4: S3 overwrites S2 with (t2: B), appends (t4: C), and commits",
        explanation:
          "S3 safely commits index #2 from its own Term 4 (indirectly committing B). If the Figure 8 rule was OFF, committed (t1: A) was just overwritten by (t2: B)—data loss!",
        contractTag: "State Machine Safety",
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
    shortName: "2. Reordered Packet",
    name: "Reordered AppendEntries: Why followers never truncate matching suffixes (§5.3)",
    stakes:
      "Networks delay and reorder packets. If an older, shorter replication packet arrives after a newer one, blindly slicing the follower's log would erase already-committed entries.",
    ruleLabel: "Prefix-preserving log merge",
    ruleCode: "conflict === entries.length => keep log untouched",
    steps: [
      {
        title: "Term 1: S1 elected leader",
        explanation: "S1 wins Term 1 with S2's vote and prepares to replicate client commands.",
        contractTag: "canGrantVote",
        run: c => {
          c.timeout("s1");
          c.deliverRequestVote({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 });
          c.deliverVoteResponse({ term: 1, from: "s2", to: "s1", granted: true });
        },
      },
      {
        title: "S1 sends 1-entry packet [(t1: A)] — delayed in the network",
        explanation:
          "S1 appends A and sends packet #1 to S2, but the network holds packet #1 in flight.",
        run: c => {
          c.clientRequest("s1", "A");
          c.sendAppendEntries("s1", "s2", 0);
        },
      },
      {
        title: "Newer 2-entry packet [(t1: A), (t1: B)] overtakes and commits",
        explanation:
          "S1 appends B and sends packet #2, which arrives first. S2 stores both entries and S1 commits through index #2.",
        contractTag: "mergeLog · computeCommitIndex",
        run: c => {
          c.clientRequest("s1", "B");
          const ae2 = c.sendAppendEntries("s1", "s2", 0);
          const resp = c.deliverAppendEntries(ae2);
          c.deliverAppendResponse(resp);
          c.advanceCommit("s1");
        },
      },
      {
        title: "Delayed 1-entry packet finally arrives — suffix preserved",
        explanation:
          "findFirstConflict sees every incoming entry already matches S2's log, so mergeLog returns S2's full 2-entry log intact instead of truncating B.",
        contractTag: "findFirstConflict · mergeLog",
        run: c => {
          c.deliverAppendEntries({
            term: 1,
            from: "s1",
            to: "s2",
            prevLogIdx: 0,
            prevLogTerm: 0,
            entries: [commandEntry(1, "A")],
            leaderCommit: 0,
          });
        },
      },
    ],
  },
  {
    id: "stale-leader",
    shortName: "3. Stale Leader Fencing",
    name: "Stale Leader Fencing: Higher terms and log freshness protect committed data (§5.2, §5.4.1)",
    stakes:
      "A partitioned leader still thinks it is in charge. Raft fences its writes with higher terms and blocks it from winning re-election with an outdated log.",
    ruleLabel: "Term & log-freshness guards",
    ruleCode: "reqTerm >= currentTerm && isLogUpToDate(...)",
    steps: [
      {
        title: "Term 1: S1 wins leadership, appends (t1: A), then partitions",
        explanation:
          "S1 accepts command A locally, then loses contact with {S2, S3} before replicating it.",
        run: c => {
          c.timeout("s1");
          c.deliverRequestVote({ term: 1, from: "s1", to: "s2", lastLogIdx: 0, lastLogTerm: 0 });
          c.deliverVoteResponse({ term: 1, from: "s2", to: "s1", granted: true });
          c.clientRequest("s1", "A");
        },
      },
      {
        title: "Term 2: Majority {S2, S3} elects S2 and commits (t2: B)",
        explanation:
          "While S1 is cut off, S2 wins Term 2 from S3, replicates B at index #1, and commits it.",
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
        title: "Stale Term-1 leader S1 tries to replicate (t1: A) — fenced!",
        explanation:
          "S2 rejects S1's Term-1 AppendEntries (1 < 2), and the Term-2 reply forces S1 to step down to follower.",
        contractTag: "canAcceptAppend",
        run: c => {
          const staleAe = c.sendAppendEntries("s1", "s2", 0);
          const resp = c.deliverAppendEntries(staleAe);
          c.deliverAppendResponse(resp);
        },
      },
      {
        title: "Lagging S1 campaigns in Term 3 — votes denied",
        explanation:
          "S1 increments to Term 3 and asks S2 and S3 for votes, but both refuse because S1's last entry (t1) is older than their committed (t2: B).",
        contractTag: "canGrantVote · isLogUpToDate",
        run: c => {
          c.timeout("s1");
          c.deliverRequestVote({ term: 3, from: "s1", to: "s2", lastLogIdx: 1, lastLogTerm: 1 });
          c.deliverRequestVote({ term: 3, from: "s1", to: "s3", lastLogIdx: 1, lastLogTerm: 1 });
        },
      },
    ],
  },
];
