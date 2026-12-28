# C4 even 4242222 and 4242223 pending terminals

Source-only alternatives for every unverified terminal under these two parents at 89a9f8fd69caecf1c7b87a917d490aa4d6f7d825. No launch or checker verdict. The ongoing six-join run is disjoint. Higher joins must wait for the exact child receipts.

The manifest binds the 27 sources to their target, ordered proposed ancestors, input hashes and replacement hashes. Four short inputs remain byte-identical. The other 23 repack the same indexed operations in consecutive parts and drop unused aliases. Their decoded token digests and block sizes are in bounded.json. For each changed or retained source the pinned lint result equals the original lint.json entry. Whole-parent acceptance requires the actual checker.

From the containing 424222 directory with pinned original package, staged OMA checkout, and indexed selection tree containing cases.json, parents, proofs and reductions, reproduce in an empty output directory.

    python3 -B bounded27.py "$PACKAGE" "$OUT"
    python3 -B check27.py "$OUT" "$OMA" "$PACKAGE"
    python3 -B finish27.py "$OUT" "$OMA" "$INDEXED"
    diff -r --exclude README.md offline27 "$OUT"
