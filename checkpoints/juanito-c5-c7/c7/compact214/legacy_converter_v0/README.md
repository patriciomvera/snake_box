# compact214 legacy converter v0 (immutable, published as-is)

These are the exact scripts that produced all 172 accepted compact214 roots (COMPACT_214_READY, aca92933). They are copied byte-for-byte from the box and were not modified. No new search, no new Lean runs.

## Files (SHA-256)
- emit_compact_214.py 54504f41361bf882a924d93531cf4b27a3eab440a4c920708122c5ee072c279f (parser + emitter + local verifier)
- batch_emit_compact_214.py 879b08498a433b14d30b974a41c0aeb8661374bac2dd3e26718ed4cb153d4436 (emit + official lint for the plan, auto-split > 500000 B)
- plan_compact_214.py 3eacd06cbcfff3f170616cdeb014ad89f581f528e086926ff7aeba9f46f78157
- verify_batch_compact214.py c0a0ac11ab14a9f1cdd8b69b69daad5d35a740b9c6c275407fe3dc314e1005fa
- generate_c7_splits.py d6da61503c6e45b3bc1f971502ffeeb37e31cd0c33f76421f3791f043913b7ab (dependency: read_bits, combine)
- build_vseven_21433121_store4.py 38679b59d3fe98a7d06d7890f996c95e83618e79b3b82362bb4f175a5ffd919f (dependency: the ReplayFast block is extracted from its `replay_fast_block = """..."""` string)

## Legacy parser
`extract_leaf_dag(txt)` reads an existing PKG terminal source:
- `def s0 : Store := <tree>` with `.fork`/`.tip`/`leaf N` (leaf N = read_bits(7128, N));
- every `theorem okK : fits (run n sJ idx (Replay.Compact.unpack _ _ code))`; code is decoded per step i=idx+k with tag=c%4: tag 0 gives (i-1, (c/4)%32768) and c/=131072; tag 1 gives ((c/4)%32768, i-1) and c/=131072; otherwise w=(c/4)%2^30 gives (w%32768, w/32768) and c/=2^32. Every resolvent is asserted equal to combine() and res_py();
- `theorem last ... : Sat f T` gives the target value; the live DAG is the backward closure from the last node equal to T; a 0-step leaf uses s0 slot 0.
`extract_leaf_clauses_and_proofs(txt)` maps root clauses to their existing proof terms (exact s0 tree vs proof tree walk).
`emit_compact_root(root_key, cases, out_path)` merges the leaves under root_key onto a shared s0 union, packs tokens with ReplayFast.packedGroup (max depth 6, 15-bit token slot<<2|tag, fail-closed roundtrip guard), imports the root's parent reduction and closes each branch with the peel lemma.

## Input schema
`cases.json` from the q7-terminal package: key `vseven_delivery<digits>` gives {target, file (relative to the package), sha256, inputs[], subgoals}. The leaves under a root are the keys with that prefix and subgoals == 0.

## Hard-coded paths (edit before running elsewhere)
W=/workspace/snake-in-the-box-q7/reflective_replay_work, PKG=/workspace/snake-in-the-box-q7/c7_delivery_work/repo/checkpoints/q7-terminal, WORK=/workspace/snake-in-the-box-q7/c7_compact_emission_work, generate_c7_splits import from /workspace/snake-in-the-box-q7/c7_delivery_work, lock /tmp/q7_lean_slot.lock, checker 26b4f6bc.

## Known-good command (one root)
    python3 -c "import json,sys; sys.path.insert(0,'.'); import emit_compact_214 as ec; from pathlib import Path; c=json.load(open(ec.PKG/'cases.json')); print(ec.emit_compact_root('vseven_delivery214131212', c, Path('/tmp/out.lean')))"
Accepted example: vseven_delivery214131212, emitted source SHA 4d30c8e4990ba82581ee1d13f58ac76526e1d17c7c6586ddce32343a6796cdae, kernel accepted in 46.0 s, peak tree RSS 9288 MiB, axioms within propext, Classical.choice, Quot.sound.
Full batch: `python3 batch_emit_compact_214.py` (reads compact_214_plan.json).

## Limits (please read)
- `emit_compact_root` asserts at least 2 leaves under root_key. It has NEVER converted a single terminal leaf: batch_emit_compact_214.py lists single leaves in `extra_single_leaves` and leaves them as the original PKG sources. So the 12 loose leaves (for example 21413142324) were never emitted in compact form by this tool. Using the parser on one leaf would need a new single-leaf wrapper, which is UNVERIFIED until an unchanged kernel pass.
- No private banks and no credentials are included.
