# zh5_R1_H1_R1_H2_R1_H4

**UNVERIFIED — source only, no checker receipt**

Scope: ZH5.R1.H1.R1.H2.R1.H4 (whole subtree, root reduction ZH5.R1.H1.R1.H2.R1.H4.R1)
Scope root target: `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H4.R1`

Nothing in this package has been checked by the official checker in this packaging step. No Lean and no checker were run to build it. Every node must be checked with the pinned checker `26b4f6bc54ca49aa93a9f51111849daac01d9519` (Lean v4.33.1) before it counts as accepted.

## Contents

- `package.json`: one entry per included node (tag, kind, exact Lean target, source path, bytes, SHA-256, ordered ancestry root→node, ancestor members used, checker ancestors required, exact checker command), plus the dedup list `already_accepted_excluded` and the dependency list.
- `reductions/`, `proofs/`: the `.lean` sources of the included nodes.
- `deps/`: copies of the already-accepted ancestor reductions that the checker loads for these nodes and that lie outside this subtree (not package nodes; do not re-check them).

## Counts

- Nodes in the whole subtree: 339
- Included (to check): 338 (115 reductions, 223 proofs), 75629385 source bytes
- Excluded as already accepted: 1

## Source provenance

- local indexed bank, unchanged: 338

## Already accepted (excluded, dedup by target)

- `ZH5.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H1` (proof), target `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H1` — accepted receipt(s): local `ib_zh5_H1_leaf_max`, published `ib_zh5_H1_leaf_max`. NOTE: the receipt sha256 `5128f52effc44ffd2d4dfa15f7802cc53043cda392dacc644ac31e2e2275d13b` (463114 B) differs from the current indexed-bank source sha256 `a687f685b845b5494d6c51a3f344785eb3e558967229c158335dfff529f6add4` (463466 B); excluded anyway because dedup is by target.

## Dependencies outside the package (already accepted)

- `deps/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.lean` — C5.H2.H1.R1 (6636 B, sha256 `9ef134cb553eba9dfea104df9b963eedfed6fa03831550ccb65eb8f83f73ad9f`), published at `checkpoints/juanito-c5-c7/c5_h2_h1/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.lean`, accepted
- `deps/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.lean` — ZH5.R1 (4934 B, sha256 `15a6efd4bbf88d0531ce66ed77460267d941019d85aed63a495eb3cbac439020`), published at `checkpoints/juanito-c5-c7/c5_h2_h1/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.lean`, accepted
- `deps/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.lean` — ZH5.R1.H1.R1 (39257 B, sha256 `99efe9f5c4e5b6d85e6806b9ee99908e9433f2ca6b5fe32e48126ada76e2a93b`), published at `checkpoints/juanito-c5-c7/c5_h2_h1/indexed_bank/zh5/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.lean`, accepted
- `deps/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.lean` — ZH5.R1.H1.R1.H2.R1 (2004 B, sha256 `3ba3945e947de5fc09e0512f74be12ca2dc613b7ed59227400efcea172b202a6`), published at `checkpoints/juanito-c5-c7/c5_h2_h1/indexed_bank/zh5/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.lean`, accepted

## How to check a node

From the repository root of branch `checkpoint/juanito-c5-c7`, use the `checker_command` of the node in `package.json`. It calls the published wrapper:

```
python3 checkpoints/juanito-c5-c7/c5_h2_h1/scripts/check_c5_node.py --tag <tag> --kind <kind> --target <target> --src <package source> --out-dir <receipts>/<tag> \
  --extra-red-dir checkpoints/juanito-c5-c7/packages/zh5_R1_H1_R1_H2_R1_H4/reductions \
  --extra-red-dir checkpoints/juanito-c5-c7/packages/zh5_R1_H1_R1_H2_R1_H4/deps \
  --extra-red-dir checkpoints/juanito-c5-c7/c5_h2_h1/indexed_bank/zh5/reductions
```

The wrapper also looks in `c5_h2_h1_collective/reductions` first; the `--extra-red-dir` arguments supply the package reductions, the dependency copies and the published-style indexed-bank reductions. Ancestor reductions inside the subtree that were excluded as already accepted are available from the published tree (`checkpoints/juanito-c5-c7/c5_h2_h1/indexed_bank/zh5/reductions/`) — add that directory as an extra `--extra-red-dir` if a child of an excluded reduction is checked and the file is not found. Check reductions before the nodes that depend on them (children), following `ancestry_root_to_node`.

Tag scheme: tag = "ib_zh5_H1" + suffix of the target relative to ZH5.R1.H1, dots -> underscores (same scheme as /tmp/run_zh5_h1_block.py).

Rules: axioms only within {propext, Classical.choice, Quot.sound}; no `native_decide`, no `sorry`; source size target <= 500,000 B (hard max 524,288 B). Static inspection of these sources found no violations (see `static_checks` in `package.json`); this is not a kernel check.
