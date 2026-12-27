# C7.H1.H2 Original Proposition Submission Package (Left to Solve / OMA)

- **Target original proposition:** `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2` (`C7.H1.H2`)
- **Status:** **PARTIAL / OPEN** — Root chain, `vseven_delivery1` (V36a33) and `vseven_delivery2144` are 100% chain-closed; `vseven_delivery214` has remaining admissible PKG obligations; 4 exact missing-source obligations (`vseven_delivery211`, `212`, `213`, `22`) block full original closure (see `BLOCKERS.md`).
- **Official checker commit (unchanged):** `26b4f6bc54ca49aa93a9f51111849daac01d9519`
- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **PKG commit (archived certificates & exact reductions):** `e79ea292835bcf53577e29694057375f16e90225` (`checkpoints/q7-terminal`)
- **Secondary receipts commit:** `e5776ac9259b92b4f6dfc8fcb1a1758317fb61a2`
- **Kai reconciliation commit:** `0bf610506643abc1b5873a9f74a4d6abfec9b84d` (`origin/checkpoint/c7-receipt-reconcile`, superseding `7979cb306e7a1e475474bc4a4040ea25df113dcb`)

---

## 1. Left to Solve (OMA) Original-Proposition Submission Format

Derived directly from the pinned official checker `26b4f6bc54ca49aa93a9f51111849daac01d9519`:
- `tools/lint.py`:
  - `reductions/<X>.R<n>.lean` splits target `<X>` into 2–4 hypotheses `H1..Hk` with `H1 → … → Hk → X` in namespace `OMA.R_<sanitized>`.
  - `proofs/<X>.R<n>.H<k>.lean` proves step `H<k>` of merged reduction `reductions/<X>.R<n>.lean`.
  - Maximum source size: **524,288 bytes (512 KiB)** per file.
  - Static gate rejects `sorry`, `admit`, `axiom`, `native_decide`, `run_cmd`, and unauthorized imports (only required parent `OMAReductions.*` / `OMAStatements.*` + `Mathlib`).
- `tools/check.sh`, `tools/oma_stage.lean`, `tools/oma_audit.lean`:
  - Stages exact merged ancestor reductions into `OMAReductions`, compiles the candidate under Lean 4.33.1, runs `oma_guard.lean`, and verifies via `oma_audit.lean` that `main` depends **only** on `{propext, Classical.choice, Quot.sound}`.
  - An original proposition `X` is closed when its root reduction `reductions/<X>.R1.lean` and every descendant reduction/proof down to terminal leaves (`proofs/<...>.lean`) are accepted under matching staged ancestor hashes.
- `reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.lean`:
  - Merged OMA parent ending at `H3` (`C7`, `c 0 = 7`).
  - Two upstream parent reductions bridge from `R2.H2.R1.H3` to `C7.H1.H2` (copied in `upstream_parents/`):
    1. `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.lean` (splits `C7` → `C7.H1`, `C7.H2`)
    2. `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean` (splits `C7.H1` → `C7.H1.H1`, `C7.H1.H2`)
  - Root reduction of `C7.H1.H2`: `vseven_delivery0` (`...R1.H3.R1.H1.R1.H2.R1.lean`, accepted, also copied in `upstream_parents/`).

---

## 2. Package Contents

| File | Description |
|---|---|
| `ORIGINAL_PACKAGE_MANIFEST.json` | Complete machine-readable tree of all 3,727 nodes (3,723 PKG nodes + 4 missing-source blockers) with status, receipt paths, source paths, SHA-256 hashes, and axioms |
| `DEPENDENCY_TREE_SUMMARY.json` | Per-branch counts (top-level, level-1 `2141..2144`, level-2 `21411..21444`, level-3 incomplete subtrees) |
| `ROOT_PRIORITY.json` | Critical-path verification order (mirrored to `/tmp/c7_root_priority.json`), ordered by fewest remaining obligations per root branch, excluding Kai's 25 queued reductions |
| `ACCEPTED_SOURCES_AND_RECEIPTS.tsv` | Flat TSV index of every accepted node (leaves and reductions) with exact source SHA-256, verdict SHA-256, receipt path, and axioms |
| `AXIOM_AUDIT.json` | Full axiom audit of every published `verdict.json` on `checkpoint/juanito-c5-c7` (100% within `{propext, Classical.choice, Quot.sound}`, 0 `native_decide`) |
| `upstream_parents/` | Self-contained copies of the 2 upstream ancestor reductions above `C7.H1.H2` plus root reduction `vseven_delivery0` |
| `BLOCKERS.md` | Exact list of all structural missing-source blockers, remaining PKG obligations, and estimated costs |
| `SHA256SUMS` | Integrity manifest for every file in `original_submission/`, verified with `sha256sum -c SHA256SUMS` |

---

## 3. Root Dependency Tree Status (Snapshot at Package Assembly)

All top-level reductions (`vseven_delivery0`, `1`, `2`, `21`, `214`, `2141`, `2142`, `2143`, `2144`) are **already accepted**.

| Root Branch | Effective Nodes | Leaves Accepted / Total | Reductions Accepted / Total | Kai Queue | Blocked (No Source) | Remaining | Status |
|---|---:|---:|---:|---:|---:|---:|---|
| `vseven_delivery1` (V36a33) | 5 | 4 / 4 | 1 / 1 | 0 | 0 | **0** | **100% CLOSED** |
| `vseven_delivery211` (U60a21 H1) | 1 | 0 / 0 | 0 / 0 | 0 | 1 | **1** | **BLOCKED (no source)** |
| `vseven_delivery212` (U60a21 H2) | 1 | 0 / 0 | 0 / 0 | 0 | 1 | **1** | **BLOCKED (no source)** |
| `vseven_delivery213` (U60a21 H3) | 1 | 0 / 0 | 0 / 0 | 0 | 1 | **1** | **BLOCKED (no source)** |
| `vseven_delivery214` (U60a21 H4) | 3,711 | 1,252 / 2,783 | 453 / 928 | 25 | 0 | **2,006** | **IN PROGRESS** |
| `vseven_delivery22` (Global coverage) | 1 | 0 / 0 | 0 / 0 | 0 | 1 | **1** | **BLOCKED (no source)** |

### Breakdown of `vseven_delivery214` (Critical Path Order)

1. **`vseven_delivery2144`**: **100% CLOSED** (187/187 leaves, 62/62 reductions, 0 remaining).
2. **`vseven_delivery2143`**: **189 remaining** — `21433` is 100% closed; `21431` (3) and `21432` (3) need only Kai-queued reductions; `21434` needs `214341` (137 leaves + 44 reductions) + 2 Kai-queued reductions (`214342`, `214344`).
3. **`vseven_delivery2142`**: **413 remaining** — `21424` is 100% closed; `21421` (6) and `21422` (1) need only Kai-queued reductions; `21423` needs `214231` (309 leaves + 95 reductions) + 2 Kai-queued reductions (`2142321`, `2142322`).
4. **`vseven_delivery2141`**: **1,404 remaining** — `21411` (1) and `21412` (1) need only Kai-queued reductions; `21413` needs `214132` (186L+56R) and `214131` (279L+83R) + 3 Kai-queued; `21414` needs `214143` (162L+42R) and `214141` (458L+130R) + 3 Kai-queued.

Note: `vseven_delivery21433121` is accepted as a direct leaf proof (SHA-256 `c80e5b8abbf7140124275c95918c142c0ccd3ff57347bd1ddb6b95523e1db60e`), superseding its 4-way PKG split (`214331211..214331214`); those 4 children are marked `superseded_by_direct` and excluded from pending obligations.
