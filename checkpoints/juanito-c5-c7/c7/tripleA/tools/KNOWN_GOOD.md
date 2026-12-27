# TripleA Leaf Emitter — KNOWN GOOD (v1)

**Status:** VERIFIED by unchanged official checker `26b4f6bc54ca49aa93a9f51111849daac01d9519` (Lean `v4.33.1`)
**Supersedes:** `emitter_provisional_v0/` (commit `b8febae06`, left untouched as immutable historical snapshot)
**Date:** 2026-12-27 (UTC-3)
**Allowed axioms:** `[propext, Classical.choice, Quot.sound]` (no `native_decide`, no `sorry`, no new SAT/path search)

## Verified Emitter Artifacts (`emitter_v1/`)

- `emitter_v1/emit_tripleA_leaf.py` — SHA-256: `588c71a2c38836f46ac4b578a751fe39a1bb87231b2ff054bb94edd15c343319`
- `emitter_v1/tripleA_preamble.lean` — SHA-256: `06d71312ed0446e621ef258724efe8bc91c3b070164ce430a4bf6490d2ce1ef7` (58,941 B)
- `emitter_v1/build_tripleA_preamble.py` — deterministic preamble builder
- `emitter_v1/verify_tripleA_leaf.py` — unchanged-checker verifier under `flock /tmp/q7_lean_slot.lock` with preventive pre-dispatch guard (actual bytes ≤ 524,288 B / target ≤ 500,000 B, actual `live_steps` vs planner `sub_steps` ≤ 85,174 / target ≤ 65,000, memory estimate ≤ 11.3 GiB, `tools/lint.py`, exact target guard, and axiom audit)

## Accepted Leaves (Unchanged Official Checker `26b4f6bc`)

| Leaf | Target | Steps | Bases | Bytes | Source SHA-256 | Checker Verdict | Time | Axioms |
|---|---|---:|---:|---:|---|---|---|---|
| `leaf[0]` | `...H1.R1.H1.R1.H1.R1.H1` | 0 | 1 | 65,751 | `a902df452b056f21a40cc8baeb6a853487a00b3020d2d9a42a10623e4af8e747` | `accepted` | 24.64 s | `propext, Classical.choice, Quot.sound` |
| `leaf[67]` | `...H1.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3` | 1 | 2 | 66,680 | `16c2daf1b854122cb1617b495065c20f3218ab1aa72a5b2312d89cd3005acfea` | `accepted` | 24.65 s | `propext, Classical.choice, Quot.sound` |

Full sources, `verdict.json`, `metrics.json`, `lint.txt`, and `SHA256SUMS` are published in `../accepted_leaves/`.
Size check on the largest TripleA leaf (`leaf[133]`, 56,427 one-pass `live_steps` vs 64,841 planner `sub_steps`, 2,099 base clauses): **490,024 B** (`≤ 500,000 B`, `lint.py` OK).

## Exact CLI

```bash
python3 -u emitter_v1/emit_tripleA_leaf.py \
  --res <path/to/res.txt> \
  --manifest <path/to/tripleA_compact_manifest.json> \
  --triple-dir <path/to/tripleA_work> \
  --preamble emitter_v1/tripleA_preamble.lean \
  --out-dir <out_leaves_dir> \
  --indices 0 67   # or --all
```

## Bridge Proof: `P_v` ↔ CNF Variable `v` of `physical.py` (Kernel-Verified)

For any physical cube cell variable `v ∈ 1..128`, `x = (v - 1) % 64`, `s = (v - 1) // 64`, so `v = CertH7.slot x s = 1 + x + 64 * s ≤ 280`:

1. `p := Wedge.restore27 z : Wedge.Path` satisfies `Wedge.col p i = (z i).2.val` (`Wedge.back27 z i`) and `(p i).1 = (z i).1` definitionally.
2. `Wedge.projection p hord` yields `Wedge.Sheet p k t d`; comparing `Wedge.emptyCols t` with `l` via `holes` (`length = 19`) and `sh.capacity.1` (`12 + k = 19`) gives `k = 7`, constructing `hphys : Q7.OrbitH7.Physical d t p`.
3. `Q7.OrbitH7.before (by decide)` reduces `ext p d v` to `assign p (slot x s)`, and `Q7.OrbitH7.cell` gives `assign p (slot x s) = true ↔ Seen p x s`.
4. By `Wedge.back27` and `Q7.OrbitH7.layer`, `Seen p x s ↔ (∃ i : Fin 52, (z i).2.val = x ∧ (z i).1 =/≠ (z 0).1) = P_v`.
5. Each branch hypothesis `(P_v ↔ True|False)` refutes the complementary literal bit (`2*v+1` if `True`, `2*v` if `False`) in the restricted DAG's root clause `target_val`, and `peel_all` reduces `Replay.Sat (ext p d) target_val` to `Replay.Sat (ext p d) 0 → False`.

## Compatibility with TripleB (`slotExt` / `makePhysical`)

Yes: the emitter's `OMA.solution` + `peel_all` bridge depends ONLY on:
- `slotExt : ext p d (slot x b) = true ↔ Seen p x b` (for `x < 64`, `b < 2`),
- `col p i = (z i).2.val` and `(p i).1 = (z i).1` (so `layer p i = 0 ↔ (z i).1 = (z 0).1`), and
- `Replay.Claims (ext p d) s0` for the leaf's used base clauses of `physical.py`.

Exposing `p = fun i => ((z i).1, Wedge.bits (z i).2.val)` from `makePhysical` preserves the exact 128-slot correspondence, so TripleB can reuse the same `ReplayFast.packedGroup` + `peel_all` emitter structure directly (swapping only the TripleB preamble/clause linker and `evenMask` width if `max_var` differs), with no new proof search.
