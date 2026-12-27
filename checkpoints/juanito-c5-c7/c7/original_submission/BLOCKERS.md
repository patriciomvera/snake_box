# Exact Blockers for Complete Original C7.H1.H2 Submission

Target original proposition: `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2` (`C7.H1.H2`).
Official checker: `26b4f6bc54ca49aa93a9f51111849daac01d9519` (Lean 4.33.1, max 524,288 B/file, axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`).

---

## Blocker Class A — 4 Exact Missing-Source Obligations (No Admissible Public Source in PKG `e79ea292`)

All 4 exact statement bodies and SHA-256 digests are preserved in `origin/checkpoint/c7-receipt-reconcile:checkpoints/q7-derived/c7-reconciliation-2026-12-27/missing-four.json`. All underlying base clauses and pure-Lean coverage exist in `origin/main:src/seven/` (0 `run_cmd`, no private banks needed), but converting them to admissible OMA source faces exact technical constraints:

### A1–A3. Remaining 3 Occupancy Alternatives of U60a21 (`vseven_delivery21`)
| Key | Target | Statement SHA-256 | CDCL Steps (from `U60a21Roots+Link`) | Why Missing / Technical Blocker | Estimated Cost |
|---|---|---|---|---|---|
| `vseven_delivery211` | `...R1.H2.R1.H2.R1.H1.R1.H1` | `97f712ae730267e9894cb87fe093b85a8554fd32e1d994eece6a1fb812f2c118` | ~793,000 | No public source in PKG `e79ea292`. Under current `Replay.Compact.unpack` + `decide +kernel` ceiling (~2,500 steps/leaf on 12–15 GiB RAM), 4-way splitting hits >2,000-char hypothesis limit at depth 12 (`((∃ i,...) ↔ True\|False)`). Fixable by shortening literals to `∃ i,...` / `¬∃ i,...`, but still yields ~1,500–2,000 leaves. | ~1,500–2,000 leaves (~15–25 CPU-hours single-slot or ~1–2 h parallel CI) |
| `vseven_delivery212` | `...R1.H2.R1.H2.R1.H1.R1.H2` | `a6dd4253ae82ad8cd909d7f99a0920875e97206f92e0474988988d73b9dc56af` | ~462,000 | Same as `211` (tested in `c7_delivery_work/REPORT_STEP2.md`: exceeded 1,100 leaves and hit 2,004 > 2,000 chars at depth 12). | ~1,100–1,300 leaves (~10–15 CPU-hours single-slot) |
| `vseven_delivery213` | `...R1.H2.R1.H2.R1.H1.R1.H3` | `165bdce8146410ffaa093b00fa1e390b3321864e9c6c9ca7edc91e0e7cb4fcb2` | ~564,000 | Same as `211` / `212`. | ~1,200–1,500 leaves (~12–18 CPU-hours single-slot) |

**Combined A1–A3 cost (current replay format):** ~3,500–4,500 additional leaves + ~1,200–1,500 reductions (approx. 35–60 CPU-hours single-slot). With a more compact linear/reflective Lean 4.33.1 kernel verifier (50k–200k steps/leaf within 12 GiB), A1–A3 collapse to ~10–30 leaves.

### A4. Global Profile Coverage Exclusion (`vseven_delivery22`)
- **Key:** `vseven_delivery22`
- **Target:** `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2`
- **Parent:** `vseven_delivery2` (SHA-256 `326d1c134041b4340f82745d7b95d53a0e18fc83e84c1b70960a524e85128892`)
- **Statement SHA-256:** `ae46342a4ed6fe137a5d85b543cbe5e810c4afb948b433da3e421358d656a306`
- **Why missing (exact structural blocker):**
  1. **Hypothesis compression bridge needed:** `vseven_delivery2` `H2` already uses 1,862 chars; stacking the remaining 10 `U` groups as explicit 7-tuples exceeds OMA's 2,000-char limit. Verified feasible design (`REPORT_STEP2.md`): collapse immediately to `¬ CaseWitness 7` (~350 chars, as in `Profiles11.lean`) and apply pure-Lean `Seven-Coverage-v1` (386.8 KiB) + `Seven-Foundation-07` (186.5 KiB) in 2–3 reductions `<= 512 KiB`, keeping all hypotheses `<= 1,100` chars.
  2. **Combinatorial explosion under current `Replay.Compact.unpack` + `decide +kernel`:** `vseven_delivery22` covers the remaining **10 `U` groups + `TripleA` + `TripleB` = 1,048 of 1,059 LRAT parts** (~99% of C7's 281,015,012 bytes of archived traces; 47,916 base clauses in `src/seven/*Roots.lean`). At the empirical ~2,500 steps/leaf ceiling on 12–15 GiB RAM, naive splitting would generate **~500,000 OMA leaves** (infeasible for sequential or CI-matrix verification).
- **Estimated cost:**
  - Under current `Replay.Compact.unpack` + `decide +kernel`: **~500,000 leaves** (computationally infeasible as individual OMA jobs).
  - With a compact linear/reflective kernel verifier in Lean 4.33.1 supporting 50k–200k steps/leaf within 12 GiB and `<= 512 KiB`: **~200–1,000 leaves** + 2–3 pure-Lean coverage reductions.

---

## Blocker Class B — Remaining Admissible PKG Obligations Under `vseven_delivery214`

All candidate sources already exist in PKG `e79ea292` (and Store4 generator in `c7/parallel_bundle/`); they only need official checker verification (no new searches):

| Subtree | Pending Leaves | Pending Reductions | Kai-Queued Reductions | Est. Single-Slot Box Time (~40s/leaf, ~15s/red) |
|---|---:|---:|---:|---:|
| `vseven_delivery2143` (`214341` + Kai queue) | 137 | 44 | 8 | ~1.7 h (in progress on box) |
| `vseven_delivery2142` (`214231` + Kai queue) | 309 | 95 | 9 | ~3.8 h |
| `vseven_delivery2141` (`214132`, `214131`, `214143`, `214141` + Kai queue) | 1,085 | 311 | 8 | ~13.4 h |
| **Total `vseven_delivery214` remaining** | **1,531** | **450** | **25** | **~18.9 h single-slot (~1–2 h on 20-shard CI/Codespaces)** |

Exact ordered verification list is in `ROOT_PRIORITY.json` (and `/tmp/c7_root_priority.json`). Kai's 25 queued leaf-closed reductions are excluded from the local worker queue to prevent duplicate runs.

---

## Blocker Class C — Out-of-Scope Sibling Proposition (`C7.H2.H2`)

- **Target:** `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2`
- **Status:** Out of scope for `C7.H1.H2`, listed for completeness of full `C7`: **0 public cases** in PKG `e79ea292`. Needs its own public profile bridge (reusing the closed `vseven_delivery1` V36a33 donor; see `BRANCH26.md` and `REPORT_STEP2.md`).
