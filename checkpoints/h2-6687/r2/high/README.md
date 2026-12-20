# Q7 minimum-axis 5–7

Partial local verification based on 6e569ba62327cba0a703ada9c045eca2d850a1f6. The R2 parent is pinned to PR 326128 head b09378625f658f3d53d54a525751954c09d788f9, Git blob 62b2449cfdae13a164b4ca4815c8403d1dc67cb0. The PR was open at inspection. All child IDs are provisional. No submission has been made.

## Replay

Use Python 3 and Linux Lean 4.33.1 on PATH in this directory.

    bash check.sh

This command needs no private modules, Mathlib, solver or generated proof banks. It checks SHA-256, the exact parent blob, and the minimum-split proof against the H2 declaration extracted verbatim from that parent. It checks each draft reduction and proof, including the statement guard and axiom report. The local harness replaces the two public imports with Lean and the preceding checked declarations. Assembly.lean is the final section included by replay.py. The final module checks all four proofs together with one shared copy of the geometric lemmas. It renames OMA.solution to avoid collisions. Evidence stays in the printed output directory.

For a separate local preflight, use a disposable copy of the pinned open-math-agents tree containing the proposed ancestors. Copy reductions and proofs from this package into the corresponding folders of that copy. Run the following command with its absolute path.

    bash preflight.sh "$STAGED_OMA"

This uses the pinned tools/check.sh lint entry point, Lean's upstream import stager and the merged-dependency linter. The standalone files in proofs import only their immediate public ancestor and Mathlib. Full verification needs those ancestors incorporated and the pinned Mathlib project. Neither a staged tree nor the lightweight replay establishes official acceptance.

## Checked consequences

The namespace prefix is OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2. The H2_R1 reduction under it uses the actual minimum at axis zero. A minimum of seven includes the two excess flips. It needs all three exclusions.

| Minimum | Established in this package | Still required by highWithForks |
|---|---|---|
| 5 | fiveNoFork, H2_R1_H1_R1.H3 | H2_R1_H1_R1.H1 triangle and H2_R1_H1_R1.H2 triangle-free fork |
| 6 | sixNoFork, H2_R1_H2_R1.H3 | H2_R1_H2_R1.H1 triangle and H2_R1_H2_R1.H2 triangle-free fork |
| 7 | repeatedMissing and distinctMissing, H2_R1_H3_R1_H1_R1.H1 and H2_R1_H3_R1_H2_R1.H1 | H2_R1_H3_R1_H1_R1.H2 and H2_R1_H3_R1_H2_R1.H2, respectively one nine and two eights with a fork on every axis |

The terminal exclusions are unconditional at the stated subcase types. The reduction highWithForks has six premises and concludes the exact R2.H2 proposition. None of the three complete minimum classes has been discharged by this package. The six-premise application is a local composition of the smaller checker-format reductions.

## Why the cuts work

A fork is a crossing port with two distinct other ports, each sharing a neighbor with the central one. The projection and capacity proofs adapt Higher.Projection and Higher.Capacity to explicit runs. Each of three same-color ports has six neighbors. At most two of the six are occupied per port. At five and six crossings the opposite color has at most nine holes. Their union has size at most 15. A single intersecting pair could save at most two out of the 18 incidences, so a fork must exist.

At seven or more crossings the color bound is different. Without a fork the intersection graph is a matching. Each pair contributes at least ten neighbors and each isolated port six, giving at least 5k. At most 2k are occupied and there are only 12+k holes, giving at most 3k+12. At k=7 the bounds are 35 and 33, and the gap increases. Wedge.goodAt and Wedge.countAt check an arbitrary coordinate transposition against the ordered path and the actual flip count. Wedge.forkAt proves the cut on every axis with at least five flips.

## Native route

native/NativeLeaves.lean is an optional integration file. It is excluded from the source-only replay and the public checker files. It imports the private AxisAdapter and Children modules from the 39e187382 integration workspace. Modular.five, Modular.six, and Modular.seven map each corresponding CaseWitness exclusion separately to the exact minimum leaf. Modular.combine still requires all three exclusions. No bank was loaded for these implications. See native/README.md for reuse and the storage measurement.
