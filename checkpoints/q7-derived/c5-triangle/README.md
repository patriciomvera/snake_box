# C5 triangle: exact transfer from H1 to H2

The fixed originals C5.H1.H1 and C5.H1.H2 remain pending. This standalone Lean 4.33.1 source proves the exact implication `triReuse5 : TriH1 → TriH2` with exactly [propext, Classical.choice, Quot.sound]. No private imports, solver calls, native_decide, or new axioms.

The proof uses 48 checked single-port alternatives and the unique residual pair {24,31}; finite parity/capacity and exact signed coordinate isometries map every possible five-crossing port set with the triangle {0,40,48} to a donor recognized in TriH1. Both exact statements are copied from the fixed ledger. Thus H2 no longer requires independent combinatorial proof generation when H1 is delivered.

The original H1 still requires the pure exclusions of archived triangle groups, the shared root12 donors P127/P1221/P1231, and F61. Finite geometry identifies 147 feasible configurations (102 triangle, 37 shared root12 donors, 8 F61). C5.H2's no-triangle assumptions alone are not sufficient for this transfer; these shared donor exclusions must be unconditional for the specified ports. No original is counted closed by this checkpoint.

Raw archived certificates and LRATs remain private. No change to main, upstream, checker, workflow or existing jobs.
