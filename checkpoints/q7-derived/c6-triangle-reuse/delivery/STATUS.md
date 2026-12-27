# Staged source-only delivery for original C6 triangle pair

The two actual reductions share precisely the two real unresolved H1 subsets
`[7,9,11]` and `[25,33]`. The second reduction additionally asks for the
geometric normalization already proved in the 59,637-byte autonomous H3 child.
The child does not assume either unresolved subset.

The exact staged ancestry matches:
- original triangle parent SHA-256 594f4623d603c550c4ea88116900e1a3bc845306696d533f88dca892276421fa;
- preceding C6 parent SHA-256 2b1d004e3d5e83b766e2222a9cc285694f6c9150da6834a84109ac5730c8250a.

**Evidence:** unchanged official lint at 26b4f6bc54ca49aa93a9f51111849daac01d9519
passes all three files. Lean 4.33.1 exact statement guard was run locally
on byte-identical imported definition slices, preserving the exact
upstream declarations, and passed all three. The two reduction main
theorems use only propext. The geometry child uses propext,
Classical.choice and Quot.sound. The full unchanged official checker,
which additionally compiles all actual ancestor modules importing pinned
Mathlib, was dispatched separately; its final verdict is not yet available.

No original proposition has been counted as completed. All unresolved
G-group and R7/R21 source certificate obligations remain necessary. No
upstream submission, private proof bank or checker modification.
