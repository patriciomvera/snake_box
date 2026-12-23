# C3.H2.H3 and C3.H2.H4 endpoint checks

Source checkpoint 39b0714ae53ea5a9a63a9e435dd13c2f1e449a21.
Both prefixes through C3Sat.marked_ends passed before dispatch.
See H3.json and H4.json for timing, peak RSS, toolchain and hashes.
The local prefix uses the recorded smaller Mathlib imports. The official candidates retain the submission imports and original OMA.solution declarations.

From this directory in a pinned Lean 4.33.1 environment with Mathlib on LEAN_PATH, run

```bash
set -eu
ulimit -s 65536
out=$(mktemp -d)
for r in 3 4; do
  f=checkpoints/q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H$r.lean
  git show "299aea93171dc8f70d02a86a0c92ba63e391c951:$f" > "$out/orig$r.lean"
  python3 optimize.py "$out/orig$r.lean" --prefix > "$out/P$r.lean"
  python3 measure.py "$out/P$r" timeout 160 lean -j1 -s65536 "$out/P$r.lean"
  tail -1 "$out/P$r.log"
  python3 optimize.py "$out/orig$r.lean" | cmp - <(git show "39b0714ae53ea5a9a63a9e435dd13c2f1e449a21:$f")
done
```

The separate H4 diagnostic emitted monotonic markers before lines 5587 and 5616, 103 ms apart with async elaboration disabled. Its last marker was 6084. It provides no whole-file verdict.

## Official run 51348463995

The check logs contain selected public lines with timestamps removed and the compressed verdict. The JSON files contain the decoded verdicts. The verdict field determines acceptance.

* [H3](https://github.com/patriciomvera/snake_box/actions/runs/51348463995/job/158637567162) was rejected for timeout after 1801.76 seconds in Lean. The diagnostics include ambiguous residual at 5994. No completed guard or axiom audit. The last emitted diagnostic does not locate the timeout.
* [H4](https://github.com/patriciomvera/snake_box/actions/runs/51348463995/job/158637566649) was rejected for compilation errors after 1263.96 seconds in Lean. Ambiguous residual at 6032 and invalid simp theorem at 6361. The guard passed but OMA.solution used sorryAx.

Zero new complete verdicts. Fixed ledger stays at 17/40.
