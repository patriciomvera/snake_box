# C6 triangle — exact checked transfer

Base checkpoint: `423048a028ea262e93d67fce1b4c3bdaa82b5d79`. Lean 4.33.1.
The original propositions are the two children of the exact reduction
`SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1`
(parent SHA-256 `594f4623d603c550c4ea88116900e1a3bc845306696d533f88dca892276421fa`).
`TriH1` has exact original expression SHA-256 `6f125622375b87280dd523c472c6e33ae8bd60beb744cb3bdce15b64aae2fbb5`.
`TriH2` has exact original expression SHA-256 `ef29b5c7439a45be1233443c5ec0f414bb581fbbaa976abbdcb7b17b9ff02afa`.

The standalone `TriangleReuse.lean` proves `triReuse : TriH1 → TriH2` with only
`propext, Classical.choice, Quot.sound`. Lean exit 0, elapsed 17.190 s with
`lean TriangleReuse.lean`. SHA-256
`511a328a33eb9b729bdd92003b55d88ee5497d6a8d0d8198d13f7c1699e2cd98`.
No private dependencies, sorry, axioms introduced, native_decide, or solver calls.

A path with six crossings has exactly six distinct double columns. Starting
with 0, 40, 48, choose three other distinct columns. The 48 possibilities
for each extra follow from the certified port nonadjacency lemma and
the exhaustive Fin 64 table. 27 extra columns individually map by checked
signed coordinate permutations to a known H1 case, 16 violate a same-parity
subset capacity bound. The remaining five columns are 24, 31, 35, 37, 38.
All ten triples of those five are separately checked by exact Lean kernel
computation: either port independence/capacity fails or a cube isometry maps
a subset onto 0, 40, 48 and an H1 port. Therefore any such path transforms
to a path with the identical side profile, valid adjacency and a forbidden H1
configuration. This proves the exact implication and makes a separate proof
of H2 unnecessary once H1 is formally delivered.

The generator employs only finite geometry, not new path or SAT search.
To reconstruct the data table run `python gen_reuse6.py && python gen_small.py`
in an empty directory containing both generators.

**Status:** Exact transfer theorem verified by local Lean kernel. Neither
original is counted as closed by this checkpoint alone: the G-group
refutations for H1 must first be delivered in the allowed source format.
This commit makes no upstream submission and does not modify the checker.
