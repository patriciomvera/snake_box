# Necessary conditions on the common 26-edge pair

**Historical stage.** See [the complete public-source certificate](../geometry26/README.md) for the replacement coverage and all four checker lanes.

This is a supporting theorem. It adds no public subgoals. It does not exclude every pair.

The four targets C2.H2.H1, C3.H1.H1, C3.H2.H1 and C3.H3.H1 have the same declaration body. Given the five-dimensional bound and the negation of that body, `Q6TwoAxis.Pair26.consequence` yields a pair with all of the following properties simultaneously.

* The first path has 14 to 25 edges. Neither path can be extended at either end while preserving joint inducedness. An extension would contradict the shared 27-edge theorem.
* A least-used axis gives one to four double columns and four more holes than doubles. Each projected color has at most four holes. When the minimum is four, a minimizing axis can be chosen with four holes of each color.
* The four endpoint columns are distinct. A double needs exactly three neighboring holes plus the number of endpoints on it. If any double needs four, the minimum is four and all other doubles have the opposite color and demand three.

The last step still requires a proof that no pair satisfies these conditions. The two-endpoint exclusions for a single path do not settle this four-endpoint problem.

## Replay

Run `lake env bash /absolute/path/to/pair26/check.sh` from a project with the pinned Mathlib, or run `bash check.sh` with the equivalent Lean path. Use Linux Lean 4.33.1. The script checks the four statements, extracts the common body from the eight PAIR source files and verifies the local source hash before checking the lemmas and comparing their axiom reports. `Spec.lean` supplies only definitions. The local replay takes the five-dimensional theorem as a parameter. Public PAIR files use the actual ancestor theorem. The proof of extension adapts the growth lemma in the C3.H1 parent.

To check the source assembly alone, run `python3 assemble.py "$(mktemp -d)"` here. This performs no Lean replay.
