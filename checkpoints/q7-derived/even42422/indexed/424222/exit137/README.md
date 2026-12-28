# Two source-only candidates after exit 137

No dispatch or Lean verdict. These candidates are excluded from run 52282253475. Each uses five blocks. The decoded token stream matches the indexed input, with the same target and ordered ancestors. Memory use remains unmeasured.

From the containing 424222 directory with the exact original membership package and its ancestors staged in a dedicated pinned OMA checkout, run

    python3 -B bounded_exit137.py "$PACKAGE" "$OUT"
    python3 -B check_exit137.py "$OUT" "$OMA" "$PACKAGE"
    diff -r --exclude README.md exit137 "$OUT"

The two scripts check the original statement, operation count, token digest, ancestor hashes, source limit and unchanged lint. The receipt ledger is unchanged.
