# C5 and C6 witness applications

Local Linux checks only. No new proposition credit. The submitted candidates are staged on snake_box only. Their complete sources including certificates are in checkpoints/q7-terminal at the revision in candidate27.json. Keep upstream batches gated on unchanged ancestors.

For C5 square 21 the tree rooted at square5_delivery244 has 49 terminal files and 16 four-way joins. Each join branches on two physical occupancy facts. The full ancestry, file hashes and subgoal counts for this subtree are in candidate27.json. The rest of square 21 and square 31 remain open. Leaf27 and Join27 check the first resolution replay and joins in separate modules. Test24432 checks the single-clause case together with its ancestors. The local wrappers start at the copied projected premise. They do not check that premise against upstream. Use the official workflow on the pinned candidate files with their exact staged ancestry for that check.

For C6 the same inverse packing lemma serves both R7 and R21. The two conditional applications restore the projected sheet with six double columns and the original endpoint equality. Both physical exclusions are still needed. The local harness SixCheck26 includes the copied parent. It does not substitute for an official verdict.

Use the pinned Linux Lean 4.33.1 and Mathlib environment from q7-terminal. From this directory run

    set -eu
    export LEAN_PATH="$PWD:$LEAN_PATH"
    for n in SixCheck26 SixBind27 FiveBank26 Leaf27 Join27 Test24432; do
      lean -j1 -s65536 -o "$n.olean" "$n.lean"
    done

The local sources omit trailing spaces for Git. Both local and published SHA-256 and the actual axiom lists are recorded. The official source is standalone and does not import these local modules. The workflow runs cap3.sh in a new isolated scope for each file. A runner may reuse the pinned Mathlib installation across files.
