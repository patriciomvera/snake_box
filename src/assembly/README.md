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

## Joint Linux check of crossings 2 and 3

Use the seven external Q7-crossing2-cache.tar.zst parts and the supplied
Audit.lean in one directory. Start in the repository root with LEAN_PATH
set to the verified ThreeClosed object directories and their dependencies.
Use Linux Lean 4.33.1 and a fresh writable directory for the extraction.

```bash
set -euo pipefail
repo=$PWD
parts=/absolute/path/to/crossing2
out=$(mktemp -d)
c3=${LEAN_PATH:?set the ThreeClosed import path}
(cd "$parts" && sha256sum -c "$repo/manifests/crossing2-cache.sha256")
cat "$parts"/Q7-crossing2-cache.tar.zst.part00{0..6} | tar --zstd -xf - -C "$out"
cmp "$parts/Audit.lean" "$out/handoff/Audit.lean"
LEAN_PATH="$out/cache-portable" lean -j1 "$out/handoff/Audit.lean"
cd src/assembly
export LEAN_PATH="$out:$c3:$out/cache-portable"
lean -j1 -o "$out/Assemble.olean" Assemble.lean
lean -j1 -s65536 -o "$out/AfterTwoThree.olean" AfterTwoThree.lean
```

The two caches shared 1,922 byte-identical modules in this check.
The conclusion excludes an ordered 52-vertex path given the four remaining
case exclusions. This check does not import Mathlib or prove upstream H₂.

## Counting flips in the ordered words

With the checked AllCrossings bank on LEAN_PATH, run
`lean -j1 src/assembly/CountTransport.lean` from the repository root.
The theorem `portable_cases k` identifies `CaseWitness k` with the existence
of an axis and 52 injectively ordered words whose consecutive pairs differ
on that axis exactly k times. It uses the original ordered adjacency condition
in both directions. It imposes no minimum-axis or extra endpoint assumption.
See audits/portable-count.log for the axiom audit.
