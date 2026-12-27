# C7 Compact Emission & Official Kernel Gate Measurements (`vseven_delivery211..213`, `vseven_delivery22`)

- **Official checker (unchanged):** `26b4f6bc54ca49aa93a9f51111849daac01d9519` (Lean 4.33.1, <= 524,288 B/file, axioms `{propext, Classical.choice, Quot.sound}`, no `native_decide`/`sorry`/`run_cmd`).
- **Inputs used:** strictly existing verified proofs, roots, links, and Kai's `ROOT-DELIVERY.json` (`5f7a9c6f`) + `pack-existing-store4.py` (`3edbe44c`). Zero new SAT or path searches.

---

## 1. Real Official Kernel Gate Capacity (`ReplayFast.packedGroup`)

Measured directly with the unchanged official checker `26b4f6bc` on a 15 GiB RAM Linux box (`LEAN_NUM_THREADS=1`, coordinated via `flock /tmp/q7_lean_slot.lock` alongside the active `214` worker), using Kai's `pack-existing-store4.py` (`--max-depth 6`, word-sequence roundtrip preserved, `set_option maxRecDepth 524288 in`, `set_option maxHeartbeats 2000000000 in`, both lint-legal per `tools/lint.py:880`):

| Mode | Resolution Steps | Words | Source Bytes | Wall Time | Peak Tree RSS | Official Verdict | Axioms |
|---|---:|---:|---:|---:|---:|---|---|
| `packedGroup` (`d=4`) | 2,302 | 612 | 179,296 B | 41.25 s | 9,013.9 MiB | **accepted** | `propext, Classical.choice, Quot.sound` |
| `packedGroup` (`d=6`) | 2,302 | 612 | 179,098 B | 38.98 s | 8,983.5 MiB | **accepted** | `propext, Classical.choice, Quot.sound` |
| `packedGroup` (`d=6`) | 4,604 | 1,228 | 188,394 B | 40.80 s | 9,104.9 MiB | **accepted** | `propext, Classical.choice, Quot.sound` |
| `packedGroup` (`d=6`) | 9,208 | 2,452 | 206,915 B | 43.67 s | 9,443.2 MiB | **accepted** | `propext, Classical.choice, Quot.sound` |
| `packedGroup` (`d=6`) | 18,416 | 4,904 | 243,988 B | 53.16 s | 9,946.0 MiB | **accepted** | `propext, Classical.choice, Quot.sound` |
| `packedGroup` (`d=6`) | 36,832 | 9,808 | 318,172 B | 77.43 s | 9,930.9 MiB | **accepted** | `propext, Classical.choice, Quot.sound` |
| `packedGroup` (`d=6`) | 73,664 | 19,616 | 466,577 B | 120.64 s | 11,284.7 MiB | **accepted** | `propext, Classical.choice, Quot.sound` |
| **`packedGroup` (`d=6`)** | **85,174** | **22,680** | **512,980 B** | **126.05 s** | **11,292.0 MiB** | **accepted** | `propext, Classical.choice, Quot.sound` |

**Key finding:** The Lean 4.33.1 kernel is **not** the bottleneck — the 524,288 B source-size limit is reached first (~85,000–90,000 steps per leaf at ~4.0 B/step incremental encoding, ~1.1 ms/step incremental time, ~11.3 GiB peak RSS). Note: at 73,664 steps, `maxRecDepth 65536` failed with `maximum recursion depth has been reached`; raising it to `maxRecDepth 524288` (lint-legal) resolved it cleanly.

---

## 2. Verified `tools/lint.py` Reduction Format Rule (Kai)

Verified directly in `tools/lint.py` @ `26b4f6bc` (lines 1283–1286):
- Each submission may import its genuine parent reduction transitively (never arbitrary siblings).
- Reduction files may declare **only** `def H1..Hk : Prop` (2–4 genuine premises, <= 2,000 chars each, no dummy `H`, no other top-level `def`/`abbrev`/`inductive`/`structure`/`class`/`instance`), **plus already-proved theorem-only helper lemmas**.
- Common certified replay soundness lemmas over built-in `Nat` (`replay_lsb_pow2`, `replay_evenMaskSmall_even`, `replay_or_sat`, `replay_resolve_sat`) are proved **once** in the genuine ancestor reduction `v22_R1_H1_R1` and reused transitively by all descendants; executable wrappers (`Store4`, `Prog`, `packedGroup`) remain local in proof files.

---

## 3. Officially Verified Root & Whole-Group Gates for `vseven_delivery22` (`C7.H1.H2`)

All 5 gates passed `tools/lint.py` and the unchanged official checker `26b4f6bc` with axioms `[propext, Classical.choice, Quot.sound]`:

| Gate | File | Bytes | SHA-256 | Wall Time | Peak RSS | Verdict |
|---|---|---:|---|---:|---:|---|
| `v22_R1` (root split: 12 groups + 2 triples + geometry `H3`) | `v22_gates/reductions/...H2.R1.lean` | 5,571 | `0162133dd98f9d5f7c18acf3afdb202f24af2689429ae3dab20abb3654cc99e8` | 14.85 s | 7,464.8 MiB | **accepted** |
| `v22_R1_H3` (complete exact geometric coverage, 233 rows / 14,912 transitions) | `v22_gates/proofs/...H2.R1.H3.lean` | 201,877 | `8fadac5645b8285504ea5edf65fdad9d7fc2adc5cec80814057a951a0def8d92` | 302.70 s | 10,549.1 MiB | **accepted** |
| `v22_R1_H1_R1` (12-group split: `V36a33` + `U60a21` + 10 `U` groups + 4 shared replay theorems) | `v22_gates/reductions/...H2.R1.H1.R1.lean` | 8,574 | `1af4db651b644e3e74c1f6c4f1515526d662a8f7f1439ba89f27a18deadbcc6d` | 15.22 s | 7,503.7 MiB | **accepted** |
| `v22_R1_H1_R1_H1` (whole-group `V36a33`, deduplicated shared header) | `v22_gates/proofs/...H2.R1.H1.R1.H1.lean` | 470,493 | `c0573dff08292d8085af5fef9e1ea2f289d114f20c20773b10ef5051e36115f1` | 188.78 s | 10,982.4 MiB | **accepted** |
| `v22_R1_H2_R1` (2-triple split: `TripleA [6,40,48]` + `TripleB [0,3,63]`) | `v22_gates/reductions/...H2.R1.H2.R1.lean` | 1,640 | `8ce9df29ff9fa22fb0dbcb7f599c419a512eef063f5352fbf07d9d53c576adff` | 13.18 s | 7,461.9 MiB | **accepted** |

---

## 4. Remaining Obligations & Exact Input Blocker

With the measured ~85,000 steps/leaf official kernel capacity:
- **`vseven_delivery211` (~793k steps):** collapses from ~1,500–2,000 leaves to **~10–12 leaves** (~20–25 min single-slot).
- **`vseven_delivery212` (~462k steps):** collapses from ~1,100–1,300 leaves to **~6–8 leaves** (~12–16 min single-slot).
- **`vseven_delivery213` (~564k steps):** collapses from ~1,200–1,500 leaves to **~7–9 leaves** (~15–18 min single-slot).
- **`vseven_delivery22`:** `H3` (exact geometric coverage) and `V36a33` (1 of 12 groups) are **officially accepted** above. Remaining: `U60a21` (shared with `vseven_delivery21`), the 10 remaining `U` groups (`U20a13`, `U20a19`, `U20a25`, `U20a7`, `U24a11`, `U24a7`, `U24a9`, `U36a13`, `U36a7`, `U60a7`), and `TripleA`/`TripleB` UNSAT replays — ~35x fewer leaves than before.

**Exact blocker on this box:** The archived historical LRAT/RUP proof traces (`seven/U60a21.lrat.gz.001`, `seven/U20a13.lrat.gz.001`, ..., `seven/U60a7.lrat.gz.001`, `Q7-TripleA-exact-direct-rup-source.tar.gz`, and TripleB RUP trace) are kept outside Git (per `README.md` / `manifests/available.sha256`) and are **not present on this box**. Because new SAT/path search is strictly prohibited, emitting the Store4 packed proofs for `211/212/213`, the 10 `U` groups, and `TripleA/B` requires mounting or supplying those archived LRAT/RUP traces (no new search needed once supplied).
