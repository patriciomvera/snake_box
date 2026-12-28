# Four-block alternative for nine failed 424222 terminals

Static only. No job dispatch. Uses the same genuine ancestor theorem projections and the public indexed input programs. Requires the tools next to this file at the same revision and the public package P at 5ebcbcf387547f64d9e92dc2ada2778443b5b7b8 under checkpoints/q7-even-42422-membership.

```sh
python3 -B bounded.py "$P" "$OUT"
cmp bounded.json "$OUT/bounded.json"
# Optional static reproduction with the plan's proposed parents staged
python3 -B check_bounded.py "$OUT" "$OMA" "$P"
cmp bounded-lint.json "$OUT/bounded-lint.json"
```

The generated files are OUT/KEY.lean. Use the original case file path and ordered ancestry from bounded.json. Each blocks entry records original token count, resolution count, and live store entries explicitly carried. The unchanged official checker must still perform merged staging, Lean, guard and axiom checks before any acceptance.

The emitter preserves all slot IDs, operation order and resolution steps. Four balanced subprograms with three splice4 certificates split the original program at loads. Only slots read before the next overwrite need a matching carried value. Each checkpoint is compared against its actual preceding base, including values retained by earlier checkpoints. Each cut requires fits4 by definitional reduction. The final accumulator must be zero. The decoder uses 14-bit operations with the corresponding shifts in stepWord_sound and 9-bit literal indices, both checked for representability. Padding consists solely of no-ops. No external data or evaluator is used by Lean.

The byte ceiling is respected for every generated file. Hashes include the ordered ancestor chain, the original indexed input, the candidate and the unpacked token sequence. The separate static test decodes the emitted expressions, verifies the operation bytes and counts and compares the entire target lint report against the pinned original. Runtime and memory effects are unverified.
