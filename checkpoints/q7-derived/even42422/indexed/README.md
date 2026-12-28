# Indexed resolution claims for C4 even 112256

These are reproducible alternatives for the unstarted 4242232 and 4242233 subtrees only. The original graph, accepted ancestors and active jobs remain untouched. Use one version of a subtree throughout. Changing the root changes the ordered lineage of every descendant.

Each genuine reduction keeps its exact H definitions and main proof. It now also proves balanced conjunctions indexed by pivot and archived upC clause ID. Each projection path in index.json selects a specific derived clause. The bank takes the validity predicate, actual mask function, unit proof, resolver and upC rule as Lean arguments. It checks all neighbor conditions by decide and applies the resolver once per selected pair. Descendants instantiate those arguments with their existing witness, unit and model proofs and project the exact result. There are no new OMA hypotheses or data declarations. Store4 programs remain byte-identical. The technique factors repeated input resolutions, and does not shorten unrelated downstream traces.

The 679 shared claims replace 21,400 occurrences across both trees. Total source savings including the two updated reductions are 419,025 bytes. The largest source is 510,947 bytes. Full target lint at 26b4f6bc54ca49aa93a9f51111849daac01d9519 passed on both complete trees. The standalone Lean 4.33.1 audit checks all 17 helper theorems and 17 typed projection tests with propext only. The tests quantify over the precise upC and resolver signatures. They do not claim complete witness or OMA.solution verification. No Actions jobs scheduled here.

## Reproduction

Use this directory as the working directory. Set pkg to the absolute path of checkpoints/q7-even-42422-membership at 5ebcbcf387547f64d9e92dc2ada2778443b5b7b8. The emitter checks the source manifests. For each node use the emitted KEY.lean at the indexed file path when present and the original file otherwise. The ordered inputs come from cases.json. The index records the exact replacement SHA and all ancestor hashes.

```bash
set -eu
work=$(mktemp -d)
for k in 4242232 4242233; do
  python3 emit.py "$pkg" "$work/$k" "$k"
  cmp "$k/index.json" "$work/$k/index.json"
done
python3 transfer.py "$work/4242232" "$work/4242233" > "$work/Transfer.lean"
lean -j1 -M2400 "$work/Transfer.lean" > "$work/audit.log"
cmp audit.log "$work/audit.log"
```

Each lint.json maps a key to the unchanged tools/lint.py output for the candidate and its staged parent chain. No private input is required.
