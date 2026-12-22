# Q7 verification results

The candidate branch starts at [a92f1d7](https://github.com/patriciomvera/snake_box/commit/a92f1d7863a2d729554ec17c2c3a0d82808ecb73). The [workflow run](https://github.com/patriciomvera/snake_box/actions/runs/51078041056) uses Linux Lean 4.33.1 and the unmodified checker from [the staged upstream pin](https://github.com/lefttosolve2/open-math-agents/commit/26b4f6bc54ca49aa93a9f51111849daac01d9519). Each job requires Mathlib and formal-conjectures readiness before checking a file.

Only a proof with zero subgoals closes a leaf. Each accepted reduction validates its implication. Descendants of the two C7 profile reductions are listed separately. None of these records indicates an upstream submission. The exact prior reductions must land on main before dependent filings.

See the [ledger](LEDGER.md) for the statements and the [source kit](../q7-twenty/README.md) for the replay commands. Run `python3 verify.py` from this folder to check hashes, ancestry, candidate identity, statuses and the named axiom reports offline.

## Complete proof candidates

| Target | Checker verdict | Subgoals | Job | Time (s) | Axioms |
|---|---|---:|---|---:|---|
| [C4.H1](evidence/c4_three/receipt.json) | [Proof accepted](evidence/c4_three/verdict.json) | 0 | [four](https://github.com/patriciomvera/snake_box/actions/runs/51078041056/job/157715531704) | 128.52 | [propext, Classical.choice, Quot.sound](evidence/c4_three/check.log) |
| C5.H3 | Pending | 0 | — | — | — |
| C6.H3 | Pending | 0 | — | — | — |

## Reductions

| Target | Checker verdict | Subgoals | Job | Time (s) | Axioms |
|---|---|---:|---|---:|---|
| C2.H1 | Pending | 4 | — | — | — |
| C2.H2 | Pending | 4 | — | — | — |
| C2.H3 | Pending | 2 | — | — | — |
| C3.H1 | Pending | 4 | — | — | — |
| C3.H2 | Pending | 4 | — | — | — |
| C3.H3 | Pending | 3 | — | — | — |
| [C4.H2](evidence/c4_rest/receipt.json) | [Reduction accepted](evidence/c4_rest/verdict.json) | 2 | [four](https://github.com/patriciomvera/snake_box/actions/runs/51078041056/job/157715531704) | 10.17 | [propext, Classical.choice, Quot.sound](evidence/c4_rest/check.log) |
| PAIR.H1 | Pending | 2 | — | — | — |
| PAIR.H2 | Pending | 2 | — | — | — |
| PAIR.H3 | Pending | 2 | — | — | — |
| PAIR.H4 | Pending | 2 | — | — | — |
| C5.H1 | Pending | 2 | — | — | — |
| C5.H2 | Pending | 2 | — | — | — |
| C6.H1 | Pending | 2 | — | — | — |
| C6.H2 | Pending | 2 | — | — | — |
| [C7.H1](evidence/c7_nine/receipt.json) | [Reduction accepted](evidence/c7_nine/verdict.json) | 2 | [profiles](https://github.com/patriciomvera/snake_box/actions/runs/51078041056/job/157715531980) | 98.45 | [propext](evidence/c7_nine/check.log) |
| [C7.H2](evidence/c7_eights/receipt.json) | [Reduction accepted](evidence/c7_eights/verdict.json) | 2 | [profiles](https://github.com/patriciomvera/snake_box/actions/runs/51078041056/job/157715531980) | 9.60 | [propext](evidence/c7_eights/check.log) |

## Follow-on candidates outside the twenty

| Target | Checker verdict | Subgoals | Job | Time (s) | Axioms |
|---|---|---:|---|---:|---|
| [c7_nine_no_fork](evidence/c7_nine_no_fork/receipt.json) | [Proof accepted](evidence/c7_nine_no_fork/verdict.json) | 0 | [profiles](https://github.com/patriciomvera/snake_box/actions/runs/51078041056/job/157715531980) | 16.56 | [propext, Classical.choice, Quot.sound](evidence/c7_nine_no_fork/check.log) |
| [c7_eights_no_fork](evidence/c7_eights_no_fork/receipt.json) | [Proof accepted](evidence/c7_eights_no_fork/verdict.json) | 0 | [profiles](https://github.com/patriciomvera/snake_box/actions/runs/51078041056/job/157715531980) | 16.45 | [propext, Classical.choice, Quot.sound](evidence/c7_eights_no_fork/check.log) |

Times come from the checker and include staging and import preparation. They exclude runner setup and fetching the cache. The first file in each job bears more of the shared preparation cost.

Each accepted entry records its source revision, SHA-256, run, job and verification evidence. The JSON verdict and the short log excerpt preserve the named axiom audit. The recorded evidence type indicates whether the workflow artifact was downloaded and its hash verified or the verdict came from the job log. Only public checker output is retained.
