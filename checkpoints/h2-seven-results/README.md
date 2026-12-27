# Q7 checks below [PR 335136](https://github.com/lefttosolve2/open-math-agents/pull/335136)

These are seven **reductions** with 20 explicit premises altogether. The checker validated the implications. The private applications of previous proofs are a separate local result. No private compiled objects or imports belong in an upstream submission.

The original applications used the exact definitions of the seven targets from commit `26b4f6bc54ca49aa93a9f51111849daac01d9519`. The public files were checked by the unmodified OMA client from the same revision on Linux with Lean 4.33.1. Both runners required the small cache probe and full Lake readiness before checking. The recorded Mathlib pin is `0df444a360eaa60ab8c11dca51a86af692955474`.

| Target | Remaining public hypotheses | Axioms | Seconds | Accepted record |
|---|---|---|---:|---|
| [c2](c2/status.json) | Q6 cap and middle lengths 23–24 or 25–26 | propext, Classical.choice, Quot.sound | 115.49 | [job c2](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616) |
| [c3](c3/status.json) | Larger totals 24, 25 and 26 | propext, Classical.choice, Quot.sound | 20.58 | [job c3](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616) |
| [c4](c4/status.json) | Three specified tuples and their complement | propext, Classical.choice, Quot.sound | 14.68 | [job c4](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677447616) |
| [pair](pair/status.json) | Normalized 27-edge pairs with longer length 14–17, 18–21, 22–24 or 25–27 | propext, Classical.choice, Quot.sound | 115.44 | [job pair](https://github.com/patriciomvera/snake_box/actions/runs/51068900379/job/157684069160) |
| [c5](c5/status.json) | Triangle, triangle-free fork, neither | propext, Classical.choice, Quot.sound | 100.78 | [job c5](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410) |
| [c6](c6/status.json) | Triangle, triangle-free fork, neither | propext, Classical.choice, Quot.sound | 14.08 | [job c6](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410) |
| [c7](c7/status.json) | One nine or two eights | propext, Quot.sound | 7.70 | [job c7](https://github.com/patriciomvera/snake_box/actions/runs/51066967933/job/157677448410) |

Each folder has the source digest, exact theorem, imported prerequisite, full hypotheses, checker log excerpt and upstream artifact identifiers. Times include the imported module build and omit cache setup. The first file on each runner pays the largest build cost. The initial pair attempt failed because Mathlib reserves the name `over`. Only the successful retry with `hTooLong` counts. The other six files did not change.

## Verification and submission

From this directory run the following commands. Neither posts to GitHub. The second command needs GitHub CLI read access, Git and curl.

    python3 verify.py
    python3 verify.py --main

The first command checks the saved evidence. The second also confirms the PR merge, both exact parent blobs, checker inputs and open target paths. Hold the batch on any conflict. The upstream submission consists of the seven paths in `batch.json`, copied from the adjacent `h2-seven` directory. Check for any pending duplicate PR before sending. Use the [runner instructions](../h2-seven/README.md) for independent Lean replay.
