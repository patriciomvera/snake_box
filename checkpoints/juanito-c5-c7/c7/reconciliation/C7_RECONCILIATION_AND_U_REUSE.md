# C7 Identical-Statement Reconciliation, `U60a21` Minimal Bridges, and `U`-Group Mathematical Reuse Audit

**Date:** 2026-12-28 (UTC-3)
**Branch:** `checkpoint/juanito-c5-c7` (no upstream contact/publication; `main` untouched at `63719f98`)
**Pinned official checker:** `26b4f6bc54ca49aa93a9f51111849daac01d9519` (Lean `v4.33.1`)
**Standing constraints respected:** Zero TripleA leaf runs, zero `211-214` reruns, zero TripleB edits, zero SAT searches, no repetition of the `c5d14370` `U`-archive inventory.

---

## 1. `26b4f6bc` Checker Verdict & `U60a21` Minimal Root Bridges

- **Checker rule (`CHECKER_26B4F6BC_RULES.md`):** `tools/lint.py:1025-1040` strictly forbids sibling/cross-branch imports, and `tools/check.sh:113` does not expose `proofs/*.lean` as importable modules. Therefore, identical-statement credit across branches requires **maintainer-level reconciliation** (Path A), or a full namespace retarget of the entire proof tree (Path B, 2,774 nodes per `U60a21` copy — NOT executed).
- **Verified minimal `U60a21` root bridges (BOTH `accepted` on unchanged `26b4f6bc`):**
  1. **`C7.H1.H2` (`v22`) root bridge** (`d4e26af821:retarget-prototype-v22-root.lean` -> `u60a21_minimal_bridges/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean`, SHA-256 `81f36d722aac4c537af692ba2121ba2c30bf4e79874238d0e85a2b34ae013029`): **`accepted`** (59.6 s, guard ok, axioms `[propext, Classical.choice, Quot.sound]`).
  2. **`C7.H2.H2` root bridge** (`u60a21_minimal_bridges/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.lean`, SHA-256 `7b2c9ec3c08115208d57114eef460e85c66977f605b8bc1424565515d3d9a99f`): **`accepted`** (43.5 s, guard ok, axioms `[propext, Classical.choice, Quot.sound]`).
- Each bridge splits `U60a21` into 4 genuine hypotheses (`H1..H4`, occupancy of cells `(50, 3)` in layer 0) that are **100% byte-identical** to the sealed `parent21_R1.H1..H4` children (`211`, `212`, `213`, `214`), avoiding **5,548** redundant node re-checks across both C7 branches.

## 2. Exact Byte-Identity Equivalence Map (`C7_EQUIVALENCE_MAP.json`)

All 12 shared obligations across `C7.H1.H2` (`parent21` + `v22`) and `C7.H2.H2` are **100% byte-for-byte identical** (exact SHA-256 match):

| Equivalence Class | Bytes | Statement SHA-256 (prefix) | Identical Step IDs | Status |
|---|---:|---|---|---|
| `U60a21` root | 696 | `7a9d378f6a452997` | `delivery2_R1.H1` == `v22_R1_H1_R1.H2` == `C7.H2.H2.R1_H1_R1.H2` | Sealed COMPLETE (`parent21`); both minimal root bridges accepted |
| `U60a21` `211` (50=F, 3=F) | 797 | `97f712ae730267e9` | `parent21_R1.H1` == `v22_bridge.H1` == `H2H2_bridge.H1` | Sealed COMPLETE (239 nodes) |
| `U60a21` `212` (50=F, 3=T) | 796 | `a6dd4253ae82ad8c` | `parent21_R1.H2` == `v22_bridge.H2` == `H2H2_bridge.H2` | Sealed COMPLETE (223 nodes) |
| `U60a21` `213` (50=T, 3=F) | 796 | `165bdce8146410ff` | `parent21_R1.H3` == `v22_bridge.H3` == `H2H2_bridge.H3` | Sealed COMPLETE (215 nodes) |
| `U60a21` `214` (50=T, 3=T) | 795 | `bdbe090be29a22fc` | `parent21_R1.H4` == `v22_bridge.H4` == `H2H2_bridge.H4` | Sealed COMPLETE (2,097 nodes) |
| 12-group donor bucket | 1,711 | `2f86ad612d3655cc` | `v22_R1.H1` == `C7.H2.H2.R1.H1` | Open (splits into `V36a33` + `U60a21` + 10 `U`) |
| Tight triples bucket | 488 | `bf26bd6d31037817` | `v22_R1.H2` == `C7.H2.H2.R1.H2` | Open (splits into `TripleA` + `TripleB`) |
| Geometric coverage `H3` | 1,989 | `e4e5d72870003f25` | `v22_R1.H3` == `C7.H2.H2.R1.H3` | **Accepted on BOTH** |
| `V36a33` group | 641 | `215508ae51fc0e49` | `v22_R1_H1_R1.H1` == `C7.H2.H2.R1_H1_R1.H1` | **Accepted on BOTH** |
| 10 pending `U` bucket | 1,656 | `07d9390ec4cfc208` | `v22_R1_H1_R1.H3` == `C7.H2.H2.R1_H1_R1.H3` | Open (prove once, reconcile once) |
| `TripleA` `[6,40,48]` | 449 | `77d0b75cc90f0aa6` | `v22_R1_H2_R1.H1` == `C7.H2.H2.R1_H2_R1.H1` | H3.H1 55/60 on Kai HF |
| `TripleB` `[0,3,63]` | 448 | `0eaf0af6bdb045e0` | `v22_R1_H2_R1.H2` == `C7.H2.H2.R1_H2_R1.H2` | Kai-owned (audit only) |

## 3. Mathematical Reuse Audit of All 10 Pending `U` Groups (`U_MATHEMATICAL_REUSE_AUDIT.json`, ZERO SAT)

All 164 seven-column sets across the 12 groups (161 pending `U` + 1 `V36a33` + 2 `U60a21`) were tested against:
1. **Full Q6 hypercube isometries** (2^6 * 6! = 46,080 automorphisms): **164 distinct orbits, 0 collisions**. No pending `U` set is isometric to `V36a33`, `U60a21`, or any other pending `U` set.
2. **Subsumption by `TripleA` `(2,4,4)`, `TripleB` `(2,4,6)`, or distance-1 pairs:** **0 / 161** contain any such subset. (`vseven_delivery1` is `V36a33`, an exact 7-set equality, not a subset ban.)
3. **`Cover.lean` `joint` and monochromatic `capacity` bounds:** **0 / 161** violate either bound (max |N(S)| = 30 <= 33; max monochromatic deficit = -2 < 0).
4. **Tighter structural checks (parity-split forced-empty `deg_S(y) >= 3` lower bound + connectedness + low-degree vertices):**

| Group | 7-sets | `TripleA/B`/d=1 | Max |N(S)| (>33) | Max mono def (>0) | Max `deg>=3` | Parity-split empty LB (>19) | Slack | Comps | Closable w/o SAT? |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| `U24a7` | 19 | 0 | 30 | -2 | 6 | 16 | 3 | 1 | No |
| `U24a9` | 11 | 0 | 30 | -2 | 8 | 16 | 3 | 1 | No |
| `U24a11` | 3 | 0 | 30 | -2 | 5 | 16 | 3 | 1 | No |
| `U36a7` | 25 | 0 | 29 | -2 | 2 | 17 | 2 | 1 | No |
| `U36a13` | 11 | 0 | 29 | -2 | 2 | 15 | 4 | 1 | No |
| `U20a7` | 52 | 0 | 30 | -2 | 8 | 16 | 3 | 1 | No |
| `U20a13` | 17 | 0 | 30 | -2 | 4 | 16 | 3 | 1 | No |
| `U20a19` | 5 | 0 | 30 | -2 | 3 | 16 | 3 | 1 | No |
| `U20a25` | 6 | 0 | 30 | -2 | 8 | 16 | 3 | 1 | No (1 antipodal `k=806`, no `TripleB`) |
| `U60a7` | 12 | 0 | 30 | -2 | 1 | 16 | 3 | 1 | No |

**Conclusion:** Because `Seven-Coverage-v1` (`v22_R1.H3`) already factored out Q6 isometries, distance-1 pairs, `TripleA`, `TripleB`, and `Cover.lean` capacity bounds, the 161 pending `U` 7-sets are irreducible residual orbits that cannot be closed by pure mathematical reuse or simple neighborhood/parity/capacity lemmas without SAT/LRAT certificates. Crucially, however, the 10-group bucket `H3` is **byte-identical** between `C7.H1.H2` and `C7.H2.H2`, so each `U` group only ever needs to be certified **once** (not twice).
