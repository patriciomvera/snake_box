# ZH5.R1.H2 — subtrees reserved for Kai

Reserved for: **Kai; Juanito's runner excludes these.** Generated 2026-12-29 (CLT, UTC-3) by Juanito. No Lean, checker, SAT or search was run to build this folder.

ZH5 prefix: `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1`

## Reserved subtrees

| # | Subtree root (label) | Root kind | Nodes | Queue positions (of 939) |
|---|---|---|---|---|
| 1 | `ZH5.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1` | reduction | 53 (17 red. / 36 proofs) | 784–836 |
| 2 | `ZH5.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1` | reduction | 58 (18 red. / 40 proofs) | 838–895 |
| 3 | `ZH5.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1` | reduction | 26 (9 red. / 17 proofs) | 896–921 |

Total: 137 nodes, pairwise disjoint, each a whole subtree (root reduction plus all descendants down to terminals). The runner queue is `packages/zh5_R1_H2/package.json` `["nodes"]`, in DFS pre-order, so each subtree is a contiguous range. At generation time the runner was on node 551 and nodes 1–550 were accepted, with no accepted node after 550. Every node in the three subtrees was unchecked, both locally (`c5_h2_h1_collective/receipts`) and in the published receipts on this branch.

Left for Juanito's runner near the end: 837 (parent reduction of roots 2 and 3), 922–927 (`…H4.R1.H3.R1`, 6 nodes) and 928–939 (`…H4.R1.H4.R1`, 12 nodes). Root 1's parent is 697.

## Files

- `ZH5.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H3.R1.KAI.json`, `ZH5.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H1.R1.KAI.json`, `ZH5.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1.H2.R1.KAI.json`: one per subtree. Each lists every node (full name, label, local tag, kind, repo source path, commit that added it, sha256, size), the ordered ancestor chain, previous raw receipts, and the pins.
- `kai_reserved_zh5_h2.txt`: the 137 reserved local tags (`ib_zh5_H2_…`), one per line. Same content as `/workspace/zh5_reports/kai_reserved_zh5_h2.txt`.
- `runner_exclude_patch.diff`: proposed minimal patch for `/tmp/run_zh5_h2_block.py`. **Not applied.**

Sources: all 137 node sources are already in the repo under `checkpoints/juanito-c5-c7/packages/zh5_R1_H2/{reductions,proofs}/`. Their sha256 was recomputed and matches `package.json`, so no copies are duplicated here.

## Ancestor chain status

- The 4 pinned base ancestors, `C5.H2.H1.R1` (`9ef134cb…`), ZH5 (`15a6efd4…`), `ZH5.R1.H2.R1`, `ZH5.R1.H2.R1.H2.R1`, `…H4.R1` and `…H4.R1.H4.R1` (queue 411): accepted, with receipt paths and commits in each JSON.
- **Not accepted yet:** `ZH5.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1` (queue 697, parent of root 1 and ancestor of all three) and `ZH5.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4.R1.H4.R1` (queue 837, parent of roots 2 and 3). Both are ahead of the runner and are not reserved. Their sources are in `packages/zh5_R1_H2/reductions/`. At 09:11 CLT, node 697 hit a `FileNotFoundError` before lint (missing deps incident). That left an empty receipt dir, which was moved to `/workspace/zh5_reports/logs/incident_0911_empty_receipt_dirs/`; no verdict was produced. The reserved nodes themselves were only logged as "skipped: ancestor failed" in that incident and were never checked.

## Previous raw receipts

None found for any of the 137 reserved nodes, in the published receipts or in the local receipts dir.

## Pins

- checker `26b4f6bc54ca49aa93a9f51111849daac01d9519`, Lean `leanprover/lean4:v4.33.1`
- `scripts/check_c5_node.py` `6c27eee1eee37035dda396da937485cd12fb50bd712b2eface14f6daa4a5d600`
- `scripts/check_c5_node_pinned_ancestors.py` `509acbb388ef50b7587a5815f26498c2fcbf42f9842a4bc489da3392446ba6d8`

## Runner exclusion

`/tmp/run_zh5_h2_block.py` has no exclusion mechanism. It skips only targets that are already accepted, and it does not rerun tags whose receipt dir already exists. The patch adds a skip for tags listed in `/workspace/zh5_reports/kai_reserved_zh5_h2.txt`, placed before any receipt-dir logic. It takes effect only when the runner is next started, between blocks. A dry simulation of the patched copy, with the checker call replaced by a no-op, skipped exactly these 137 nodes.
