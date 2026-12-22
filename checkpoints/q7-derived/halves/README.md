# Two separated runs of 13 edges

The local Lean 4.33.1 result is [classify13](Class.lean). If 28 distinct words induce two ordered 14-vertex components, a cube isometry takes their support onto one of the 15 masks in [donors](Donors.lean). The quantifier over all six-bit words in the conclusion gives both directions of membership. It says nothing yet about the remaining 24 vertices.

## Coverage

The minimum flip count can be zero. With no flips the projected endpoints of each run have opposite colors. The charge identity leaves two holes of each color. Put one at 0 and the other of that color at 3 or 15. [ZProof](ZProof.lean) uses [240 checked rows](ZCert.lean) for the other two holes, giving 21 geometry classes. With positive flip count, the 618 classes of the singleton projection suffice, using the same incidence bounds for runs of length 13.

The 72 binary certificate blocks in Tab0 through Tab5 split on the occupied layer of a single column. Every internal node requires both children. A vertex must have degree one or two. There can be at most four tips. A nonempty separated part has size at least 14. The 263 remaining masks include 14 with too few tips. The remaining 249 are mapped to the 15 donors by checking bit membership, forward and inverse adjacency, and the inverse identity on the entire cube. These are intermediate masks.

## Replay

With the pinned Mathlib cache ready as in the [terminal checker](../../q7-terminal/), use the full Mathlib environment via Lake.

    lake env bash /absolute/path/to/checkpoints/q7-derived/halves/replay.sh

The [local audit](audit.log) used the existing checked supporting modules. This package gathers the common definitions in Common13 and supplies the inline certificates as separate modules in build order. The classification is a local milestone. Neither public 13+13 ID is credited for this step.

## Endpoint certificates

C2 and C3 have independent progress files and audit logs. Use their order.txt after the common classification. Keep their module paths separate. The two endpoints on the first run and the two on the second are tips. C2 marks two of them and C3 marks three. The finite menus cover all distinct choices, including the order of the marks. Each reused mark set requires a cube map and inverse that preserve the whole donor and carry the exact mask. There are 67 C2 and 37 C3 occupancy certificates. The checker branches on vertex membership, using degrees and cardinality. C3 allows one extra degree deficit. No path search is used.

Only entries with local_checked set to true have a successful local Lean check. The field official stays false unless the official client accepts the exact statement. The terminal applications use the public expressions copied into Close2 and Close3. Recreate the single-file candidates in an empty directory with

    python3 /absolute/path/to/halves/standalone.py C2
    python3 /absolute/path/to/halves/standalone.py C3

These exports include all staged modules, even if some checks are pending. The standard checker size limit applies. The upstream exception list is unchanged.
