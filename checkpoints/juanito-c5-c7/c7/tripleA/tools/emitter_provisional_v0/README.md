# TripleA compact leaf emitter — PROVISIONAL v0 (UNVERIFIED)

**Status: UNVERIFIED.** This is an immutable snapshot of the source as of 2026-12-27 ~16:35 (UTC-3).
No leaf emitted by this exact snapshot had passed the unchanged official checker (26b4f6bc, Lean 4.33.1) at publication time.
The bridge P_v ↔ CNF var v is a design claim until the first unchanged kernel pass. When a leaf is accepted,
a `KNOWN_GOOD` reference (commit + emitter SHA + accepted leaf SHA + verdict) will be published next to this folder; this folder is never edited.

## Files
- `emit_tripleA_leaf.py` — deterministic emitter (no SAT/path search).
- `build_tripleA_preamble.py` → `tripleA_preamble.lean` (Wedge + Replay + ReplayFast + CertH7 + Q7.OrbitH7, self-contained; Wedge body taken from the published compact214 source).
- `verify_tripleA_leaf.py` — runs the unchanged checker under `flock /tmp/q7_lean_slot.lock`.

## CLI
```
python3 emit_tripleA_leaf.py --res tripleA_work/res.txt \
  --manifest tripleA_work/tripleA_compact_manifest.json \
  --triple-dir tripleA_work   # must contain the ORIGINAL physical.py (c03c6bf6…), imported for physical.C
  --preamble tripleA_preamble.lean --out-dir tripleA_work/leaves \
  --indices 0 67              # or --all  (leaf indices 0..259 in manifest order)
python3 verify_tripleA_leaf.py --indices 0 67
```
Default paths are absolute under `/workspace/snake-in-the-box-q7/c7_compact_emission_work`; override with the flags (verifier paths are constants at the top).

## Input schema
- `res.txt` (SHA a55f70bd…): `cid mask` (base, mask over bits `2|lit|+(lit<0)`) or `cid mask a b pivot`.
- manifest (`tripleA_compact_manifest.json`, SHA 733707f4…): `compact_leaves[i] = {target, parent_mod, parent_field, hyps: [[v, bool], …], sub_steps, sub_leaves}` with `v = 1 + x + 64·s` (x ∈ 0..63, s ∈ {0,1}).
- `physical.C` from the original `physical.py`; base clauses are justified by `clause_proof_call`, an exact mirror of the original TripleA `link.py` (SHA 463acd35…).

## What a leaf does
1. Restrict the archived DAG by all `hyps` at once (same rule as `plan_tripleA.py`), backward-slice live nodes.
2. Assert every set bit of the surviving root mask is falsified by a hypothesis (else abort).
3. Compile live steps into a balanced `ReplayFast.packedGroup` program (`evenMask 13`, store depth ≤ 6), emit ≤ 500 KB source.
4. Peel each surviving literal via `Q7.OrbitH7.before` + `Q7.OrbitH7.cell`:
   `ext p d v = true ↔ ∃ i, col = x ∧ layer = s`, matched against the hypothesis
   `(∃ i : Fin 52, (z i).2.val = x ∧ (z i).1 = (z 0).1)` (s=0) or `≠` (s=1).

## TripleA-specific parts (to replace for other branches)
`clause_proof_call` (link.py mirror), the `Q7.OrbitH7.cell/before` peel lemmas, `Fin 52`, `evenMask 13`, and the parent prefix in the manifest.
