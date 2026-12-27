# The shared 26-edge certificate

One proposition has four public names. In [the checker package](../../q7-terminal/cases.json) they are c2_len26 (C2.H2.H1), c3_a26 (C3.H1.H1), c3_b26 (C3.H2.H1) and c3_c26 (C3.H3.H1). Each source carries the entire proof and its certificate.

Glue the separated paths on 28 vertices, retaining the break. The longer run has 14 to 25 edges. A least-used coordinate flips at most four times. It must flip at least once by the five-dimensional bound. When the minimum is four, use the balanced choice of axis.

After projection there are k double columns and 4+k holes. Each double needs three neighboring holes. For k=1 the hole capacity is three per color, and otherwise it is four. The port charts give 15 double sets. Verified isometries preserving the double set map the admissible hole lists to 332 classes (20, 70, 86 and 156 for k from one to four).

Cert26.get associates each class with an inline binary certificate. The physical graph proof flips the layers to fix one single column. Each split selects the occupied layer of another single column. Both children must check. Terminals use degree, the four endpoints, a separated partition into halves of size at most 14, or three nonempty separated regions. A 15-vertex connected path cannot fit in either half.

## Archived supports

Run `python3 reuse.py` here. It reads the [39 saved supports and component tags](../components26/Masks26.lean) and the actual inline certificate. Each of 37 tags maps, up to exchanging sides, to a checked terminal by a coordinate permutation and translation. The two isolated-site supports violate the minimum degree condition. The reconciliation checks 48 distinct terminal masks against the saved component tags. This is a provenance check. Lean checks the component inequalities and edge separation directly in the new coordinates. No historical coverage import or path enumeration is needed.

## Reproduce the public checks

From the repository root, follow the [workflow](../../../.github/workflows/q7-terminal.yml) readiness steps on Linux. Use a separate checkout per lane.

    export GROUP=c2_len26
    bash checkpoints/q7-terminal/check-leaves.sh probe "$PWD/work-$GROUP"
    bash checkpoints/q7-terminal/check-leaves.sh warm "$PWD/work-$GROUP"
    bash checkpoints/q7-terminal/check-leaves.sh check "$PWD/work-$GROUP"

Repeat for c3_a26, c3_b26 and c3_c26. See the [fixed ledger](../FIXED.md) for recorded acceptance. These checks use staged parents. They submit nothing.

## Reuse boundary

[Local axiom output](local.log) checks the four declaration bodies with the five-dimensional bound as an explicit hypothesis. The public versions use the checked ancestor hi5.

[Route.lean](Route.lean) reuses Component26.small and the map in Q7Extend.out2. Given one of the archived masks and a 27-vertex path in it, Component26.route transports the mask to 14494073920542782603 by an adjacency-preserving injection on the cube. The other singleton mask maps its isolated vertex 20 to 25 and its endpoints 8, 13 to 0, 10. This is the input geometry of ExtDonor14.lean. Its light-side proof requires 22 edges and the three-crossing marking. It cannot discharge the 23-edge C2 middle run directly. No new public reduction was created.

    work=$(mktemp -d)
    cp ../components26/Masks26.lean Route.lean "$work/"
    (cd "$work" && lean -j1 -o Masks26.olean Masks26.lean && LEAN_PATH="$PWD" lean -j1 Route.lean)

The [saved data check](reuse.log) identifies two gaps in applying the same proof to C2.H2.H2–H3 and C3.H3.H2–H3.

* For a singleton plus a 26-edge path, the degree lower bound fails at the singleton. The tree has 5,667 zero-neighbor terminals, including 5,491 with undecided columns. These are certificate nodes, not counts of failed propositions. The singleton needs coverage before applying the donor.
* For 13+13, the 15-vertex argument fails and the minimum flip count can vanish. In 34 of the 37 archived two-component supports, at least one coordinate has no occupied edge. Coverage must admit that possibility.

The archived route via Heavy25Closed exceeds the one-file limit as written. No path searches or fresh certificates for these other cases were run.
