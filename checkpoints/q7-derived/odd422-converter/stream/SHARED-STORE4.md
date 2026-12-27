# Shared Store4 emission from existing programs

Use the public source directory checkpoints/q7-derived/odd422-converter/stream at 826f7f13a4212fa07dd3491b9d0d29c2b0e7da04. No solver, private data, network calls or verification jobs are part of this emitter. Only use an existing verified trace with its matching witness and theorem. The target and all required parents remain fixed.

## Select the existing interface

* For private def pr of type ReplayFast.Prog, use pack_c7.py directly. It is byte-identical to checkpoints/juanito-c5-c7/c7/compact_emission/scripts/pack-existing-store4.py at 74eeb4a85b90e2f3b5fcb535b7c0a8fca66d4b9d.
* For one C4 private def p followed by digits of type Prog, use emit_c4.packed on the preexisting compact program. It calls the same parse_words and emit functions. The program uses w for Prog.w4 and q for Prog.seq. The existing emitter does not support additional program declarations, other opcodes, a changed mask layout or a different soundness theorem. The original byte limits, guard, axiom audit and ancestry checks still apply.
* For C4 replay before elimination of unused stores, use prune.compact once as in lint-packed.py before calling packed. It checks equality of the decoded resolution graph. In C4 conversion the three common parent lemmas must already be available through the genuine parent chain before factoring them out of terminals. Never remove them from a standalone candidate without a matching import.

Run from the stream directory in a clean scratch copy with Python 3.11 or later and assertions enabled. Keep private inputs outside Git.

    python3 pack_c7.py INPUT.lean OUTPUT.lean --max-depth 6 --audit AUDIT.json

For the C4 style after parent reuse and dead-store elimination

    python3 -B - INPUT.lean OUTPUT.lean <<'PY'
    import hashlib,sys
    from pathlib import Path
    from emit_c4 import packed
    src=Path(sys.argv[1]).read_text()
    assert 'private abbrev w := ReplayFast.Prog.w4' in src
    assert 'private abbrev q := ReplayFast.Prog.seq' in src
    out,words=packed(src)
    b=out.encode()
    assert len(b)<=524288
    with Path(sys.argv[2]).open('xb') as f: f.write(b)
    print(len(b),hashlib.sha256(b).hexdigest(),words)
    PY

The last digest is SHA-256 of ordered little-endian eight-byte words. The decoder is terminal-only. It must not be placed in a reduction restricted to H definitions. Each packed group holds at most 64 w4 leaves. Both entry points decode the packed data in Python and require word equality. That is separate from the kernel checking the actual Lean theorem.

## Evidence and limits

The recorded kernel benchmark in [kernel_gate_measurements.json](https://github.com/patriciomvera/snake_box/blob/74eeb4a85b90e2f3b5fcb535b7c0a8fca66d4b9d/checkpoints/juanito-c5-c7/c7/compact_emission/kernel_gate_measurements.json) is packedGroup_x37_d6, source SHA-256 25db4dcbbbaff123b10d820d13241f9991e50a22d4ff666942a52c67e3746d36. The recorded checker 26b4f6bc54ca49aa93a9f51111849daac01d9519 accepted the 512980-byte benchmark in 126.05 seconds with peak RSS 11292 MiB and only propext, Classical.choice and Quot.sound. The benchmark repeats a C7 program 37 times. It does not guarantee capacity for 85174 distinct C4 resolutions. C4 uses actual encoded bytes including all bridge statements. Its exact 422241321111133 source had a local Lean test with imported helpers and the original hypothesis, without an official C4 verdict.

The [TripleA projection recipe](https://github.com/patriciomvera/snake_box/blob/61e115d1a4b221ae5fdbc02b58547666c88e9728/checkpoints/juanito-c5-c7/c7/tripleA/tools/RECIPE.md) shares physical-cell indices 1 through 128. The C4 archive also needs endpoint indices 129 through 192 and its own signed-mask convention and exact witness link. Do not transplant that C7 reduction tree or its branch labels. The shared emitter operates after projection and preserves the input program.
