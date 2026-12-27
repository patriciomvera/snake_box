# C4 odd 4214 successor checks

This branch packages a standalone public-source runner for the exact successor matrix at 1bad48cf51f521b85ebc401a9e80a0de29611089. No workflows or dispatchers are included. The runner does not query the queue. Do not launch until the coordinator has checked GitHub Actions run 51971459662 and all other active and accepted work. Omit every overlapping target. If a shard has no remaining cases, skip it entirely.

The pinned reference runner is d64eed7041e6b75394590190f700cf7e5fc2fad9 at checkpoints/q7-derived/c5-square-closure-audit/hf-retry-public.sh. All six public runner dependency blobs match. The predecessor matrix has 220 distinct groups and no overlap with the 17 here. Proposed inputs are in topological order in manifest.json. The names and Git blobs of the shared ancestors and helpers agree with the predecessor. The three new reductions are checked as targets once and staged as dependencies where required. Their clients each validate the full ancestry.

| Shard | Ordered odd4_delivery suffixes | Candidate bytes |
|---|---|---:|
| A | 42144323, 42144324, 4214434, 4214443 | 896552 |
| B | 4214433, 42144331, 42144332, 42144333 | 976818 |
| C | 421444, 4214442, 4214444, 42144334 | 933435 |
| D | 4214441, 42144411, 42144412, 42144413, 42144414 | 845782 |

Use a fresh Linux x86-64 worker with bash, Python 3, git, curl, tar, gzip and gh installed or root privileges for package installation. Do not inject tokens or mount any private source. One worker per selected shard. Invoke the saved script using bash.

    sha256sum -c SHA256SUMS
    bash hf-4214.sh --plan A

Plan mode is offline. The --verify-only mode retrieves and authenticates the public source projection without installing Lean or starting the checker. The --run mode requires separate scheduling authorization. Supply the shard letter and optionally a nonempty list of remaining full group names from that shard. Omitting names selects the entire shard. The runner does not modify the official checker or send results elsewhere.

The runner starts with an empty child environment and a private temporary HOME. It probes the pinned cache, warms once per worker and uses each unchanged check in its own clean OMA checkout. It archives and restores only known generated FC changes between checks. Any unexpected source, altered tracked file or unrelated untracked file stops the shard. The private temporary directory is retained on that worker.

Q7_HF_RECEIPT records contain group, relative file, one-based part, total parts and at most 2400 base64 characters. Collect all parts in numerical order, concatenate, base64-decode and gunzip. Check raw byte length and SHA-256 against Q7_HF_FILE, then verify checked.sha256 and Q7_HF_HASH. Require Q7_HF_ACCEPTED and a matching verdict, guard and axiom audit. Missing or truncated output is inconclusive. No original closure is implied.
