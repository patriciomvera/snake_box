# Assembly and audit boundary

The checked conditional test uses a definition slice from the two pinned
sources. It needs absolute LEAN_PATH entries for the Mathlib subset, the
verified case banks, ThreeClosed and its dependencies. Run

```bash
bash conditional.sh /path/to/reduction.lean /path/to/SnakeInTheBox.lean
```

The theorem H2_of_other_cases uses the unconditional three-crossing proof.
It takes exclusions for cases 2 and 4–7 as explicit hypotheses.
This test does not establish the upstream goal.

The separate official assembly is **pending**. It needs the full pinned
Mathlib checkout and compiled FormalConjectures dependencies. Provide the
absolute paths of the checked banks in LEAN_PATH, including the modules
imported by Bound.lean, and run from this directory

```bash
bash official.sh /path/to/reduction.lean /path/to/SnakeInTheBox.lean /path/to/mathlib
```

This compiles the original pinned reduction, the graph bridge and the final
theorem in a new directory. Audit.lean checks the explicit inequality in a
fresh process and prints the axioms of the proof. H₂ itself is a definition
of a proposition in the upstream file. The proof declaration is q7_bound.
No definition slice is used by official.sh.
