# C2.H3.H1 color and degree cuts

Run bash replay.sh in a Linux Lean 4.33.1 environment with the pinned Mathlib on LEAN_PATH. The recorded audit uses the cached local dependencies. The replay uses the public prelude shared with the 13+13 proofs.

The middle component has 25 edges. Its two ends have opposite colors. The 26 outer vertices therefore alternate in color even across the break between their two segments. Both color classes need 13 vertices. An undecided site cannot be used if adding it would exceed degree two or overfill any already occupied neighbor. The theorem pairedQuota checks the resulting upper and lower counts for either color, given the embedded ordered components, endpoint links, occupancy bounds and per-site degree ceilings.

## Exploratory impact

On 51 candidate supports from the geometric projection, the original two-deficit recurrence visited 2,276,831 nodes. The same inputs with the color and saturation cuts visited 745,843 nodes. Node counts include both decisions and terminals. These measurements do not prove coverage of those supports, verify the refutations or close C2.H3.H1. The next obligations include the witness-to-mask link, exhaustive geometry coverage, and a compact checked recurrence for the residual cases.

## Forced choices

Outer and Force package the exact endpoint deficit bounds for two separated outer segments covering 26 vertices. The first and last outer vertices have opposite colors even if a segment has length zero. For a fixed color, only one selected vertex can have fewer possible neighbors than its degree budget. Once one such vertex is known, every candidate neighbor of any different selected vertex of that color with exactly its required number of candidates is mandatory. A color with only 13 candidates must use all of them. After 13 are selected no more can be added.

The local theorem fromRuns takes an embedded ordered middle component, two embedded outer segments and their two port links. It supplies the hypotheses of these cuts. Link now derives these hypotheses and the admissible pool directly from the public witness for any faithful labeling of the cube and exact host and pin masks. Exhaustive coverage and refutation remain open. The exploratory occupancy calculation with these propagation rules visited 81,741 nodes on the same inputs. No path generation entered this measurement.

## Kernel certificate

Sweep computes all 64 degree bounds in parallel with six bit permutations. Debt derives the forced sites from the one-deficit rule for each color. Round25 proves that a valid outer pair survives one application of these rules. Run25 checks a tree encoded with six bits per binary choice. Forced steps consume no bits. A successful check proves Refuted for the specified host and pins. Out25_00 is the first checked support. The list of supports still needs exhaustive middle-component coverage. Run replay.sh for the local kernel audit.

## Projection and replay

Cover25.lean proves that any induced 25-edge middle run, given the Q5 bound, admits a minimum-axis chart from the sixteen listed double-column sets. For one through four crossings the respective hole counts by color are (3,4) in either order, (4,4), (4,5) in either order, and (5,5). Each double has three or four neighboring holes. The menu covers every admissible hole assignment. It still needs a proof that all compatible layer assignments map to excluded hosts.

The second replay stage uses the same public Common13 prelude as the first. The local audits used the corresponding split modules from the pinned build. Pop25 proves the equality of the packed counting calculation with the original list count. FastRun uses the faster formula for the remaining supports. Each Out25 module proves its own explicit host and pin exclusion. See more.txt for the current list after Out25_00. Run25 and FastRun are independent alternatives with matching declaration names, so import just one in each file.

## Checked list and missing coverage

All25 combines the 51 exclusions under the faster checker. First25 uses the exact same certificate as Out25_00 so that the combined theorem imports just one implementation. No path searches are needed. Applied25 connects the table to the C2.H3.H1 witness. End25 proves that every faithful labeling onto a listed support automatically carries both endpoint pins correctly, in either order. PPhysical proves the layer occupancy identity and the isometry used for chart coordinates.

The first missing theorem is the following host classification for an induced middle run x with 25 edges, under the public Q5 bound. Use the Word and Iso definitions in Q6TwoAxis.Pair26 and hosts25 from Cert26.L.Pair25.

```lean
∀ x : Fin 26 → Word, Function.Injective x →
  (∀ i j, edge6 (x i) (x j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) →
  ∃ f : Word → Nat, Iso f ∧ ∃ t ∈ hosts25,
    ∀ a, t.1.testBit a = true ↔ ∃ j, f (x j) = a
```

The saved exploratory layer trees contain 879,906 splits across 16,818 chart masks. A fixed-width stream using five bits per choice alone would require 549,942 bytes before adding Lean code or coverage. This rules out that encoding at 512 KiB. These counts have no role as Lean premises. No public reduction has been added and the official ledger is unchanged.
