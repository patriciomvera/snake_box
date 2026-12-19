# Transfer from the three prefix statements to crossing cases

The Lean 4.33.1 check used the definition slice described below.
`LocalPrefixBridge.to_case` converts a 51-edge induced path that crosses
every axis at least twice into a `SnakeAllCrossings.CaseWitness k` with
`2 ≤ k ≤ 7`. Two distinct step indices give the lower bound. The existing
`few_crossings` lemma supplies the upper bound.

`LocalPrefixBridge.all_three` proves the conditional implication

```lean
(∀ k, 2 ≤ k → k ≤ 7 → ¬ CaseWitness k) → (H1 ∧ H2 ∧ H3)
```

Here the three conclusions belong to
`OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R1`.
They concern the number of distinct axes in the first four and six moves.
`PrefixTrace.lean` also rules out a repeated axis at a gap of one or two
and classifies the possible early, middle and late counterexamples.
The path trace argument adapts @edjez's work. The prefix reduction is
by @bigfish170.

**The crossing exclusions remain hypotheses.** The check does not prove
the unconditional Q7 bound or constitute an official submission.
The local CountTransport dependency is outside the official import rules.

## Replay

Use Linux Lean 4.33.1, Python 3, Git and GNU coreutils. Check out
[open-math-agents](https://github.com/lefttosolve2/open-math-agents)
at the commit in `OMA_REVISION`. Use the FormalConjectures source and
Mathlib revision in [UPSTREAM.lock](../../../UPSTREAM.lock). The parent
reduction blob is unchanged between these pins.

Run from this directory. Supply the actual absolute paths for the two
prebuilt object banks. The AllCrossings bank needs its transitive imports
including Glue, OneCrossing and CrossingCaps. These objects are external
dependencies. The script compiles the local CountTransport source.

```bash
export LEAN_PATH="/absolute/path/to/AllCrossings-objects:/absolute/path/to/mathlib-objects"
bash replay.sh /absolute/path/to/open-math-agents \
  /absolute/path/to/formal-conjectures/FormalConjectures/Wikipedia/SnakeInTheBox.lean
```

Append `--prepare-only` to verify the generated source without Lean.
The script checks three upstream Git blobs, extracts the graph definitions
with the existing slice generator, and includes the exact face-reduction
H2 definition and the body of the upstream prefix reduction.
It checks both generated source hashes before elaboration.
The seven recorded axiom reports are in `expected-axioms.txt`.
The measurement covers the combined source against the slice. A build
against all of Mathlib and the full upstream parent is a separate check.
