# Corrected C3 checks

[Parallel run 51339226569](https://github.com/patriciomvera/snake_box/actions/runs/51339226569) checked commit 4b6f88c70f6867dbf6d2947df7da1e36b9612a20 against the unchanged pins in ../../q7-terminal. Both passed readiness, lint and staged ancestry. Both were rejected for exceeding the 1800-second Lean limit. No completed guard or final axiom report. Fixed ledger 17/40.

H3 and H4 JSON files are the exact decoded client verdicts. The log extracts include the original compressed verdict markers. Compare the source hashes against compat_sha256 in ../batch18/results.json. The original splice and historical inventory there refer to the pre-correction kit at 29bc396aee601995bf409b57a5edbfa20130dbc6. For this run apply compat.py once to those historical inputs, or use the current kit files directly.

| Job | Invalid simp argument frontier | Ambiguous frontier | Parser failure at i<min | Local endpoint stall |
|---|---|---|---|---|
| [H3](https://github.com/patriciomvera/snake_box/actions/runs/51339226569/job/158605911422) | 2567, 3343 | 3346 | 3367 | 5568 |
| [H4](https://github.com/patriciomvera/snake_box/actions/runs/51339226569/job/158605912193) | 2586, 3366 | 3369 | 3390 | 5599 |

Before another official attempt, qualify SnakePairPrunedFirst.frontier against Mathlib's topological frontier and separate the tokens in i < min. The official log is truncated and cannot by itself locate the active command at termination.

## Local diagnostic evidence

Separate Lean 4.33.1 prefix diagnostics with two Mathlib imports only. No diagnostic command is part of the official candidate. H4 position4 stopped at source line 5587 before marked_ends and never reached the next marker over 24 minutes. H3 tactics stopped at zero-based 5567 immediately before refine endpoint. The H4 focused test reduced the heartbeat budget only for marked_ends and reported isDefEq at Focus.lean line 5600 column 11 (one extra import line). The marked_ends blocks match exactly. This local bottleneck is independent of the earlier official errors. A possible next test is to supply the explicit path argument to endpoint before elaborating membership in ends.

Reproduce the focused diagnostic in a fresh scratch directory with the pinned Mathlib dependencies on LEAN_PATH. D points to this folder, P3 and P4 to the respective source files in the terminal kit. The time limits below are diagnostic. Expect a local timeout, not a proof.

```sh
python3 "$D/focus.py" "$P4" > Focus.lean
timeout 135 lean -j1 -s65536 Focus.lean
python3 "$D/narrow.py" "$P3" > Narrow.lean
timeout 148 lean -j1 -s65536 Narrow.lean
cp "$P4" fixed4.lean
python3 "$D/markers.py" 4
timeout 1550 lean -j1 -DElab.async=false -s65536 Loc4.lean
```
