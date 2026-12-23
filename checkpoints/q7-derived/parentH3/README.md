# Unconditional C2.H3 join

Base snake_box bd564b37678b81a661ab2c3e126e0c39cd5439d5. Linux Lean 4.33.1. The exact parent is SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3. Its trimmed expression has SHA-256 4e79ea5d8959c516f64725edb6ce4910316a83eefe3f3859f8f7cdb7030173b7.

JoinAudit.lean checks the original H3 join against the parent definition and proves the expression independently of its name. The 25-edge case uses LocalClosed. The 26-edge case uses the first 26 vertices of the 27-vertex middle run. If the chosen coordinate never changes, this prefix contradicts the same Q5 neighbor count as in LocalClosed. This eliminates both uses of the graph-to-Q5 bridge. The proof shares Common13, QDefs, QBase, Kernel, Sound, Light and the identical Iso structure. The recurrence uses FastRound, FastRun and First25 in place of the superseded Round25, Run25 and Out25_00. No path search is needed.

On the sealed module prefix containing LocalClosed, Finish, Side and LitM108 with their dependencies on LEAN_PATH, the incremental audit command is

    python3 measure.py join lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false JoinAudit.lean

The measured incremental check took 5.855 s with 2,529,804 KiB peak RSS. Lean printed only propext, Classical.choice and Quot.sound for middleFromPrefix, OMA.solution and exactParent. It reported two unused arguments and one redundant tactic. See join.log. This measurement excludes building dependencies.

For source replay use bash replay.sh /path/to/fresh-output with the pinned Mathlib environment on LEAN_PATH. Use an isolated output directory per revision. The source graph was checked against the base plus JoinAudit.lean (2,139 modules). A clean rebuild of the dependency bank was not performed. The original child sources remain in closed25, quota25 and middle26.

## Single-file measurements

The exact parent definition comes from checkpoints/q7-terminal/parents/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.lean. The join comes from checkpoints/q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.lean (SHA-256 78b666f54890800367331aa073af493889ef49229bccbbd1393807dbd4ed3756). Both standalone trials reused checked certificate data. Their unverified source files are excluded from Git.

| Candidate | Bytes | Local guard MiB | Elapsed seconds | Peak RSS KiB | Local single-file outcome |
| --- | ---: | ---: | ---: | ---: | --- |
| Original membership checks (first/) | 3903488 | 5100 | 1465.917 | 5276252 | memory_exception |
| Indexed membership checks | 3965880 | 5600 | 1343.174 | 5778184 | memory_exception |

The local runs substituted the exact parent definition and available Mathlib imports for the two public imports. They used a 1,800 second timeout and one worker. Both stopped before an axiom report. The extra memory guards were local precautions, not documented checker limits. These are failure measurements, not successful runtimes. An earlier draft with a duplicate recurrence was interrupted before either trial.

The unchanged official tools/check.sh at 26b4f6bc54ca49aa93a9f51111849daac01d9519 with the proposed parent staged rejected both at lint with "file larger than 512 KiB". Official Lean time and RAM are unmeasured. The indexed file fits 4 MiB with 228,424 bytes spare. No allowlist change, no new reduction, no upstream submission. The official count remains 17/40, including neither C2.H3.H1 nor C2.H3.H2.
