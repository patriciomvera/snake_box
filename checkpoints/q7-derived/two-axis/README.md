# Q6 two-axis projection

This is a supporting result for C2.H1.H2. The counterexample would satisfy a signed degree identity on Q5 with two double columns and exactly three holes per color. Deriving a contradiction remains open.

With Lean 4.33.1 and the pinned Mathlib available, run `lake env bash /absolute/path/to/replay.sh` from the checker project, or `bash replay.sh` with a matching Lean executable and Mathlib on LEAN_PATH. As an optional argument pass the absolute path to the parent reduction to compare its H2 definition.

The copied H2 definition comes from `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.lean` (SHA-256 `c7ed193b64dd290adfc15cbc8cdfb8594cb27ae795a480f17e1f3c48b97ecdb3`). The supporting file imports only Mathlib. It contains no OMA submission declaration.

## Saturation at a crossing

In the 5-cube each double column occupies both layers. Its two sites have at most four path incidences between them, of which two belong to the crossing. The total mass in their neighborhood is at most two. This forces at least three adjacent holes. Every one has the opposite color and that color has only three holes, so all three must be there. Equality gives exactly two adjacent single columns and excludes adjacency to another double.

Two distinct vertices have at most two common neighbors, as proved in Common.lean. They therefore cannot both require the same three holes. The two double columns have opposite colors, and every hole lies in one of their disjoint neighborhoods.

The theorem Q6TwoAxis.forcedNeighborhoods in Saturation.lean extracts all these data and the signed degree equations from a counterexample to the copied C2.H1.H2. This is a necessary condition only. The next step is to rule out the exact layer and endpoint assignments of such a witness. An unsatisfiable relaxation would suffice if the implications from the witness were proved. No official reduction or proof verdict is claimed for this case.
