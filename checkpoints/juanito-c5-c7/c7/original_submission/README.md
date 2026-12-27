# C7.H1.H2 Original Proposition Submission Package (Left to Solve / OMA)

- **Target original proposition:** `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2` (`C7.H1.H2`)
- **Status:** **PARTIAL / OPEN — No original closure claim yet.**
  - `vseven_delivery1` (V36a33) is **100% CLOSED** (5/5 effective nodes: 4 leaves + 1 reduction).
  - `vseven_delivery214` (U60a21 H4) is **100% CLOSED by reference** to Kai's verified recursive seal `branches/214/214-COMPLETE.json` (**2,097/2,097** effective nodes; `2141` = **801/801**; 0 missing, 0 active).
  - Remaining `C7.H1.H2` root dependencies: **`vseven_delivery211`, `vseven_delivery212`, `vseven_delivery213`, and `vseven_delivery22`** (owned by Kai's archive agent as appropriate; see `BLOCKERS.md`).
- **Official checker commit (unchanged):** `26b4f6bc54ca49aa93a9f51111849daac01d9519`
- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Complete 214 recursive seal:** [`b631a48a13e5195c43f1b45e29aa426bbf5478f2:checkpoints/q7-derived/c7-2141-final-ordinary/214-COMPLETE.json`](https://github.com/patriciomvera/snake_box/blob/b631a48a13e5195c43f1b45e29aa426bbf5478f2/checkpoints/q7-derived/c7-2141-final-ordinary/214-COMPLETE.json) (SHA-256 `73daeeb03642509bbb02579ccc4313ccd1b0fb99661ec2b5b6215c9d03e58d5a`, verified remote)
- **PKG commit (archived certificates & exact reductions):** `e79ea292835bcf53577e29694057375f16e90225` (`checkpoints/q7-terminal`)
- **Secondary receipts commit:** `e5776ac9259b92b4f6dfc8fcb1a1758317fb61a2`
- **Kai reconciliation commit:** `0bf610506643abc1b5873a9f74a4d6abfec9b84d` (`origin/checkpoint/c7-receipt-reconcile`)

---

## 1. Left to Solve (OMA) Original-Proposition Submission Format

Derived directly from the pinned official checker `26b4f6bc54ca49aa93a9f51111849daac01d9519` (`tools/lint.py`, `tools/check.sh`, `tools/oma_stage.lean`, `tools/oma_audit.lean`, `reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.lean`):
- `reductions/<X>.R<n>.lean` splits `<X>` into 2–4 genuine hypotheses `H1..Hk` (`<= 524,288 B`, Lean 4.33.1, allowed axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide` / `sorry` / `run_cmd`).
- `proofs/<X>.R<n>.H<k>.lean` proves each terminal leaf under its exact staged ancestor lineage in `OMAReductions`.
- Two upstream parent reductions (`...R1.H3.R1.lean`, `...R1.H3.R1.H1.R1.lean`) bridge from OMA's merged `R2.H2.R1.lean` to `C7.H1.H2` (`vseven_delivery0`); all three are copied in `upstream_parents/`.

---

## 2. Package Contents

| File / Folder | Description |
|---|---|
| `branches/214/214-COMPLETE.json` | Exact verified copy of Kai's COMPLETE 214 recursive seal (SHA-256 `73daeeb03642509bbb02579ccc4313ccd1b0fb99661ec2b5b6215c9d03e58d5a`, pinned to `b631a48a13e5195c43f1b45e29aa426bbf5478f2`) |
| `branches/214/README.md` | Pinned URL, SHA-256, effective node counts (`2141=801/801`, `214=2097/2097`), and read-only cross-check audit |
| `ORIGINAL_PACKAGE_MANIFEST.json` | Machine-readable tree of all 3,727 nodes with `vseven_delivery214` closed by reference to the seal |
| `DEPENDENCY_TREE_SUMMARY.json` | Per-branch summary with updated effective counts and remaining root dependencies |
| `ROOT_PRIORITY.json` | Historical PKG `214` priority snapshot (now superseded by COMPLETE 214 closure) |
| `ACCEPTED_SOURCES_AND_RECEIPTS.tsv` | Flat index of accepted sources/receipts on `checkpoint/juanito-c5-c7` + reconciliation |
| `AXIOM_AUDIT.json` | Full axiom audit of published `verdict.json` files on `checkpoint/juanito-c5-c7` (1,415/1,415 clean; all 14 final `2141` ordinary gates independently audited in `branches/214/`: 0 violations) |
| `upstream_parents/` | Self-contained copies of the 2 upstream ancestor reductions above `C7.H1.H2` plus root reduction `vseven_delivery0` |
| `BLOCKERS.md` | Exact remaining root dependencies (`211`, `212`, `213`, `22`) and out-of-scope `C7.H2.H2` |
| `SHA256SUMS` | Integrity manifest for every file in `original_submission/`, verified with `sha256sum -c SHA256SUMS` |

---

## 3. Root Dependency Tree Status

All top-level reductions (`vseven_delivery0`, `vseven_delivery2`, `vseven_delivery21`) are **accepted** (3/3).

| Root Branch | Effective Accepted / Total | Remaining | Status |
|---|---:|---:|---|
| `vseven_delivery1` (V36a33) | **5 / 5** (4 leaves + 1 red.) | **0** | **100% CLOSED** |
| `vseven_delivery214` (U60a21 H4) | **2,097 / 2,097** (`2141=801/801`, `2142+2143+2144=1295/1295`, `214=1/1`) | **0** | **100% CLOSED (by seal ref `b631a48a13`)** |
| `vseven_delivery211` (U60a21 H1) | 0 / — | **OPEN** | **BLOCKED (remaining root dependency — archive agent)** |
| `vseven_delivery212` (U60a21 H2) | 0 / — | **OPEN** | **BLOCKED (remaining root dependency — archive agent)** |
| `vseven_delivery213` (U60a21 H3) | 0 / — | **OPEN** | **BLOCKED (remaining root dependency — archive agent)** |
| `vseven_delivery22` (Global coverage) | 0 / — | **OPEN** | **BLOCKED (remaining root dependency — archive agent / TripleA/TripleB)** |

**No original closure claim yet.**
