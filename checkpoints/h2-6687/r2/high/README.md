# Q7 minimum-axis 5–7, partial local verification

Based on 6e569ba62327cba0a703ada9c045eca2d850a1f6. The R2 parent is pinned to PR 326128 head b09378625f658f3d53d54a525751954c09d788f9, Git blob 62b2449cfdae13a164b4ca4815c8403d1dc67cb0. Child IDs are provisional. This package has no private imports or compiled proof banks.

Run from this directory on Linux with Python 3 and Lean 4.33.1 on PATH.

    bash check.sh

The script compares the pinned parent blob, extracts its exact H2 declaration, and checks the minimum split, geometric splits and both proof bodies in fresh processes. It uses the source of the upstream statement guard. The local replay replaces the two public imports with a small Lean environment and the preceding checked declarations. The assembled module shares the proof of the geometric bound and renames the two OMA.solution declarations to avoid a collision. highRemaining is conditional. It still needs the triangle and triangle-free fork subcases for each of 5 and 6, then both profiles for 7.

The two standalone proofs discharge the H3 (no fork) subcases irrespective of the additional no-triangle premise. The projection and capacity proofs adapt Higher.Projection and Higher.Capacity to the explicit runs. Each of three same-color ports has six neighbors. At most two of the six are occupied per port. The color class has at most nine holes. Their union has size at most 15. A single intersecting pair could save at most two out of the 18 incidences. Thus one port must share neighbors with two other ports.

Separate official-format files are in reductions and proofs. The guard, kernel checks and the upstream tools/check.sh lint entry point on a staged tree are local evidence only. The parent is unmerged. Full Mathlib and upstream verification, public identifiers and submission remain pending.
