# TripleA: deterministic physical-cell projection (recipe)

Scope: `v22_R1_H2_R1.H1` (TripleA) of C7.H1.H2. No SAT/path search: the tree is a pure
projection of the archived, already-verified resolution proof.

## Inputs (original archive `TripleA-inputs.zip`, SHA-256 e818ec98…aa4)
| file | SHA-256 |
|---|---|
| `p.cnf` | 12e76e4d850218a27801a3561d62ec93e1ed522c82b5663287cda227ba19ce07 |
| `p.lrat` (29,672,256 B) | c24f73e945eb697bab2ec5fee410ad426f36d84cbb3a6f49c788ff93a32f3ed0 |
| `physical.py` (original, unchanged) | c03c6bf6a7d614a319e709733f2f0d8cbba53443dbbcd85cc079c8098751b31e |
| `trim.py` (original, unchanged) | 1e84411f3233973626afa794c41aa5b064f1cd694b04a438184d0bd683ee9851 |

## Step 1: resolution DAG (original `trim.py`, in the unzipped archive dir)
`python3 trim.py` → `res.txt` (SHA-256 a55f70bd47b622f94533a7155cb634df620cd722585addf36078cf88d7de5b4e):
4,433 base clauses + 2,869,212 resolution steps, trimmed to the cone of the empty clause.
Line format: `cid mask` (base clause from `physical.C`) or `cid mask a b pivot` (resolvent of a, b on `pivot`).
Clause mask: literal `x` → bit `2|x| + (x<0)` (bit 2k = positive k, bit 2k+1 = negative k).

## Step 2: projection planner (`plan_tripleA.py MAX_STEPS TOP_K`)
Run used for the published plan: `python3 plan_tripleA.py 55000 3`
→ `tripleA_tree_plan.json` (SHA-256 bd407c07a8ba37464b4917e877509ae44cd4ef59991d6abe949633fff360f940;
294 plan leaves, 7,313,450 projected steps, overhead 2.549×, max depth 15, 360 s).
- Branch variables are restricted to physical cell variables `v ∈ 1..128`, `v = 1 + x + 64·s`
  (`x ∈ 0..63` cube vertex, `s ∈ {0,1}` side bit). Auxiliary/encoding variables are never branched on.
- `restrict_dag(dag, v, val)` is a pure DAG restriction under the unit assignment `v := val`:
  a resolvent on pivot `v` is replaced by the premise that survives (`b` if `val` true, `a` if false);
  a resolvent whose premise no longer contains the pivot literal collapses to that premise; otherwise it is kept
  with mask `(ma ^ pos) | (mb ^ neg)`. The result is re-traced from the root, so each child DAG is an exact
  refutation of `p.cnf ∧ (v = val)` built only from steps of the archived proof (never new steps).
- Variable choice: among the `TOP_K` (3 when >200k steps, else 2) most frequent physical pivots, take the one
  minimising `max(sT,sF) + 0.3·(sT+sF)`. Fully deterministic (Counter.most_common order; no randomness).
- Recursion stops when a child has ≤ MAX_STEPS steps.

## Step 3: t356u reductions (`build_tripleA_reductions.py`)
- Groups plan subtrees with ≤ 65,000 total steps into a single compact leaf (CAP = 65000) → 260 compact leaves.
- Each internal node becomes a 2–4-premise reduction (`by_cases` on the split variable and optionally one child
  variable). Reductions contain only `H1..Hk` Prop definitions + `theorem main` (no Store4/Prog defs); 129 reductions,
  max 7,195 B, 129/129 `tools/lint.py` OK.
- **Root masks / exact physical hypotheses.** The root statement is copied verbatim from the parent field
  `…R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (the accepted v22 TripleA split). Each branch appends hypotheses
  `(P_v ↔ True|False)` for the path assignments, where
  `P_v := ∃ i : Fin 52, (z i).2.val = x ∧ (z i).1 = (z 0).1` for `s = 0`, and `… ≠ (z 0).1` for `s = 1`.
  So `s` is the side relative to `z 0` (the parent's symmetry normalisation); nothing is weakened or dropped,
  and hypotheses accumulate exactly along the path.
- Output: `tripleA_compact_manifest.json` (published at 3237bff, SHA-256 733707f4…f3) with target, parent module/field,
  exact hyps list, sub_steps and sub_leaves per compact leaf.

## Step 4: verification (`verify_tripleA_reductions.py`)
Runs the unchanged official checker (26b4f6bc, Lean 4.33.1) under `flock /tmp/q7_lean_slot.lock`.

## Shared leaf emitter: NOT yet available
`emit_tripleA_leaf.py` (bridge from `P_v` to the CNF variables of `physical.py`, plus the restricted DAG in
`ReplayFast.packedGroup`) is still being built. The mapping `P_v` ↔ CNF variable `v` has **not yet been
kernel-checked**; until a leaf is accepted, the correctness of this encoding is a design claim, not a verified fact.
It will be published here with its SHA once the first leaf is accepted.

Note: scripts use absolute paths under `/workspace/snake-in-the-box-q7/c7_compact_emission_work`; adjust `WORK`/`TA`/`LINT_PY`.
