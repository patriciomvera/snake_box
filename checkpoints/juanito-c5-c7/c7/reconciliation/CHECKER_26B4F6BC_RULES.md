# Official Checker `26b4f6bc54ca49aa93a9f51111849daac01d9519` — Exact Rules for Cross-Branch Reconciliation & Retargeting

**Date:** 2026-12-28 (UTC-3)
**Pinned checker commit:** `26b4f6bc54ca49aa93a9f51111849daac01d9519` (Lean `v4.33.1`)
**Inspected files:** `tools/lint.py`, `tools/check.sh`, `tools/oma_guard.lean`, `tools/oma_audit.lean`, `tools/oma_stage.lean`, `data/twins.json`, `tools/large_proofs.txt`.

## 1. Import & Dependency Rules (`tools/lint.py:1025-1040`, `tools/check.sh:113`)
- **First import:** For any step proof `proofs/<X>.R<n>.H<k>.lean` or reduction `reductions/<X>.R<n>.H<k>.R<m>.lean`, line 1 **must** be `import OMAReductions.<san(X.R<n>)>` (strictly its immediate parent reduction).
- **Subsequent imports:** Every remaining `import` line **must** match `^import Mathlib(\.[A-Za-z0-9_]+)*$`.
- **Sibling / cousin / cross-branch imports:** **Strictly forbidden** by `lint.py` (`only Mathlib imports may follow the first import`).
- **Proofs are not importable libraries:** `tools/check.sh:113` configures only `reductions` (`OMAReductions`) and `statements` (`OMAStatements`). A merged or accepted proof under `proofs/` cannot be imported by any other proof or reduction.
- **`data/twins.json` scope:** Only lists catalog-level twin problem pairs (13 OEIS/MO/arXiv/Erdos pairs); does not cover step-ID pairs across reductions.

## 2. Reduction Rules (`tools/lint.py:1240-1365`)
- Must open `namespace <ns>` and close `end <ns>`.
- Must declare **2 to 4** hypotheses `def H1 : Prop := ...` through `def Hk : Prop := ...` (contiguous from 1, all distinct, each <= 2,000 chars).
- No hypothesis may be trivially true/false (`_triv`), mention the target/`main`/another `Hj`, or reach the target through any local alias (`tainted`).
- No extra `def`/`abbrev`/`structure`/`inductive`/`class`/`instance` declarations besides `H1..Hk` (lemmas/theorems are allowed).
- Must contain exactly one `theorem main : H1 -> ... -> Hk -> <target> := ...`.

## 3. Proof & Guard Rules (`tools/lint.py:980-1120`, `tools/oma_guard.lean`, `tools/check.sh`)
- **Size limit:** 512 KiB (`524,288 B`) unless explicitly listed in `tools/large_proofs.txt`.
- **Statement guard:** `#oma_guard` kernel-checks `OMA.solution` (or `main` for reductions) against the exact environment constant without elaborating submission terms.
- **Axioms:** Strictly within `{propext, Classical.choice, Quot.sound}` (no `sorryAx`, no `Lean.ofReduceBool`, no `native_decide`).
- **Banned constructs:** No double-quote string literals (`"`), no metaprogramming/tactics/macros/elab, only `@[simp]` / `@[local simp]`, only numeric `set_option maxHeartbeats/maxRecDepth/synthInstance.* ... in`.

## 4. Consequence for `C7.H1.H2` <-> `C7.H2.H2` and `U60a21`
Under `26b4f6bc`, **a single Lean file cannot import a proof from another branch** to close a byte-identical statement:
- **Path A (Maintainer-level identical-statement reconciliation, recommended):** Maintainers verify byte-identity (exact SHA-256 of the `Prop` statement, `C7_EQUIVALENCE_MAP.json`) and credit the target step ID from the already-sealed proof tree without re-executing thousands of nodes.
- **Path B (Full independent retarget under `26b4f6bc`):** Re-submit the entire reduction + leaf tree under the new target's namespace/import chain. For `U60a21` alone, that would re-run **2,774 nodes** (`211`: 239 + `212`: 223 + `213`: 215 + `214`: 2,097) under `v22` and another **2,774 nodes** under `C7.H2.H2`. Per directive, we validated ONLY the two 65-line minimal root bridges and did NOT re-run `211-214`.
