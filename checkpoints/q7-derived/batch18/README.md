# Bounded batch from 490e861

[Run 51227388787](https://github.com/patriciomvera/snake_box/actions/runs/51227388787) uses d66bace, Lean 4.33.1 and the unchanged official checker at 26b4f6bc54ca49aa93a9f51111849daac01d9519. Only the matrix selection changed. The [fixed ledger](../FIXED.md) controls credit. Lint results are preflight evidence only.

| Public keys | Extraction result |
|---|---|
| C3.H2.H3 | 513958 bytes, LowClosed with ranks 9 through 11 |
| C3.H2.H4 | 367065 bytes, Rank12Closed |
| C2.H2.H4 | 7255093 bytes for the two center-24 dependencies |
| C3.H1.H2, H3, H4 | 6326803 bytes for Complete348, whose common frontier is indexed by prefix rather than by these ranks |
| C4.H2.H1, H2 | 16314516 bytes for Four, shared across the parity split |
| C5.H1.H1, H2 | 820577155 stored trace bytes for the saved group route |
| C5.H2.H1, H2 | 124705677 stored trace bytes before reuse5 |
| C6.H1.H1, H2 | 509013945 stored trace bytes for the saved group route |
| C6.H2.H1, H2 | 140058082 stored trace bytes before reuse6 |
| C7.H1.H2, C7.H2.H2 | 281015012 stored trace bytes for the same eleven U groups and V36a33 |

The two C3 candidates derive WindowData directly from the side list. This avoids pair_cap, the compiled Q6 bank and the global projection application. The splice removes the unrelated CLI, resolves C3Sat.same, scopes numeric options and applies the six verified permutations explicitly. The smaller rank numbers use shorter identifiers to fit the normal cap.

For the other lower targets the byte counts measure a conservative import splice after stripping import, option, diagnostic, comment and blank lines and skipping Q6TwoComponents. They are neither standalone proof sizes nor lower bounds. The upper numbers count actual stored LRAT inputs, some gzip compressed, once per route. Their loaders use forbidden run_cmd. Each group route is an available sufficient bank, potentially larger than a specialized proof needs. Do not sum overlapping routes.

[Existing cuts](../fork/README.md) leave triangle alternatives 24 and 31 for C5 and additionally 35 for C6. On the other fork the H1 proofs would suffice for H2 using reuse5 and reuse6. The C7 applications share certificates but have different profile hypotheses. No public leaf follows from a transfer alone. The private applications for C2 through C6 use the completed global result and cannot serve as independent proofs of it.

## Replay

Run from this folder. The public candidate files and checker kit in ../../q7-terminal suffice for checker replay. Use a separate work directory per job and follow ../../q7-terminal/README.md with GROUP=c3_rank3 or GROUP=c3_rank4. The five exception candidates are excluded.

Optional extraction using retained private inputs

```sh
for r in 3 4; do
  python3 splice.py "$r" "$INVENTORY" "$LOWER" > "$OUT/rank$r.lean"
done
python3 inventory18.py "$PRIVATE_ROOT" "$INVENTORY" "$C2" ../.. | cmp - sizes.json
```

INVENTORY is Q7-lower-inventory.zip (ced6fa961eca9c311d0cfcd46f465c36beb76d058161cd3a37a3dda51c99551c), LOWER is Q7-lower-sources.zip (171e87a7fd9925ea7da4cf46872fdfced824c2be06e81e01e44b773fc6bef371). C2 is Snake-Q7-Two-Crossings-Source.zip. PRIVATE_ROOT contains private-review and branches with the lower, C3 supplement and upper ZIPs. The inventory validates private application records and reads certificate hashes without copying banks. No new search is involved.

## Official outcomes

Both submissions passed lint and staged ancestry. The unchanged checker **rejected** both at the 30-minute Lean limit. See [receipts](results.json), [H3](c3_rank3.verdict.json) and [H4](c3_rank4.verdict.json). The timeout logs also contain elaboration errors. Neither result provides a final axiom report. Credit remains 17/40.

The local follow-up in compat.py renames segment to avoid the Mathlib collision, separates notation from identifiers and makes two simplifications explicit. Both rewritten files pass the pinned lint. Only the prefixes through C3Sat.treeSix were kernel checked on the local Mathlib subset. Neither full rewritten file has an official verdict. Resume with the corrected versions, checking the remaining tree and rank certificates under the exact parent and full Mathlib imports. No second matrix was launched.

To reproduce the local prefix checks, set LEAN_PATH to the Lean 4.33.1 Mathlib dependencies at the pinned revision and OUT to a writable folder. From here run

```sh
set -eu
for r in 3 4; do
  file=$(python3 -c 'import json,sys; print(json.load(open("results.json"))["c3_rank"+sys.argv[1]]["target"].split(".")[-1])' "$r")
  src="../../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.$file.lean"
  python3 compat.py "$src" > "$OUT/candidate$r.lean"
  python3 compat.py "$src" --prefix > "$OUT/prefix$r.lean"
  lean -j1 -s65536 "$OUT/prefix$r.lean"
done
```
