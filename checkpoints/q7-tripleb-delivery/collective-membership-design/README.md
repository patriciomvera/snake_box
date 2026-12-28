# Collective exact certificate membership (source-only, not kernel checked)

The proposed complete parent proof combines the two immutable original packed proofs into one exact DAG, sharing root masks and all exact repeated consequences. Every resolution is independently decoded and replayed from actual emitted source. Existing soundness theorem `ReplayFast.runProg_sound` establishes `Good4 f done.1` (all slots hold valid clauses); `outputs_ok` gives exact output list, and `collect` returns each clause via literal membership. Both original child physical theorem bodies retain the exact original H1/H2 statements; original parent split is unchanged, now applied to the two local proven branches. No arbitrary imports or private archive, no hash-as-truth, no new search. One global OMA.solution exact target.

**Static only. DO NOT dispatch as standard 12GiB**: source518637B, 57,368 exact resolutions (64,334 old), 2,051 exact roots, max slot4,095, actual decoded 74,880 packed tokens, exact output slots2/0. Pinned lint passes. Actual RAM/Lean kernel and OMA guard acceptance not yet measured. Current accepted/active source paths untouched. The measured B standard envelope (≤31,573 steps, ≤3,797 slots) is lower; no runtime approved.

Base pinned source 8b6f36022cb94c72b99b5f2dc8bdc34255fb519a under checkpoints/q7-tripleb-delivery/; dependency decoder/splitter pinned 8ddb9ea0ae5ac7dc29c9fb49ccb4dfd7c16bd055. Reproduction from exact source inputs (hash and bytes):
```json
{
  "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1": {
    "file": "reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.lean",
    "sha256": "3c8871dbf557a8e290c20d7c4be8d475b04c044130bb3cbaebce321725753e07",
    "bytes": 4008
  },
  "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1": {
    "file": "proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1.lean",
    "sha256": "86628704775d09b8dbc46859d31d44879a96bd22d2674c71816789db012b80d3",
    "bytes": 414947
  },
  "SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2": {
    "file": "proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.lean",
    "sha256": "78c7f9653c6a546f847b84ddabc591e8d4431cf70925448fa38b6de4085428fd",
    "bytes": 318105
  }
}
```

Use the pinned existing input manifest, `smallest-input.json` from H1-H3-exact-union-audit.json lowest collective row, and copy child files into `samples/<sha256(target)[:20]>.lean` plus parent reduction as `smallest-parent.lean`. Put decoder and split.py in parent directory. Run `emit_collective.py`, `verify_collective.py`, then unchanged pinned lint --code. Actual source SHA256 572f49afdd636e7911ba7bfee8db3657fe34de463141d84c4acf3f7cc6978e4b.
