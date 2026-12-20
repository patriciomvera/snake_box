# Q7 modular integration

Extract into a fresh directory on Linux x86-64. Install Lean 4.33.1 and Python 3.11+. From this directory use

    sha256sum --quiet -c SHA256SUMS
    bash verify.sh

The script verifies all listed files and creates an isolated working directory. It rebuilds the exact statement, minimum-axis reduction and geometric proofs from source, then compiles new checked applications of the included legacy-bank interfaces. It reports any missing minimum. The consumer needs no SAT solver. Proof terms can be inspected with e.g. lean --run Inspect.lean objects/ApiSix. The consumer depends on the original private producer checks. A small compiled interface is not an independent proof from source. The complementary private producer package describes all required higher-bank inputs and their replay.

For the full local assembly when both lower interfaces are supplied, export MATH_ROOT as the absolute bobjs directory from the pinned BoardMath.tar.zst before running verify.sh. See lower/replay-root.md for the split private adapters. The public-formalization checks and local definition-only import are different tests. The lower input slice contains the pinned four definitions and the exact H₂ statement. Official validation also requires the merged ancestor and the full pinned public context. No submission or upstream acceptance is claimed.
