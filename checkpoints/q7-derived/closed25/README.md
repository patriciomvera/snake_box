# C2.H3.H1

Local result on Linux Lean 4.33.1. The exact parent statement has SHA-256 50c2e1c582b6a405874ff7e7f9d55d744d042bdc8bae8fd10505867f72c7668b after trimming its outer whitespace. AuditClosed.lean checks both the named conclusion and this expression. Both axiom reports contain only propext, Classical.choice and Quot.sound.

LocalClosed.lean imports the sealed chart modules. The minimum flip count is positive by counting Q5 neighbors. If a coordinate never changes, the 26 projected vertices are distinct. An occupied column has at most two occupied neighbors and the six holes have at most five each. The proof uses the weaker bound of ten at a hole, already sufficient since 130 exceeds 2×32 + 8×6. This avoids evaluating the path search in the upstream private hi5 lemma. It introduces no public reduction.

For a matching completed chart prefix with all its dependencies on LEAN_PATH, from this directory run

    export LEAN_PATH="$PWD:$LEAN_PATH"
    lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -o LocalClosed.olean LocalClosed.lean
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false AuditClosed.lean

The full prefix and its replay order are at checkpoint 7819681b93d1590c965e90522f86eaa7213fdedc under checkpoints/q7-derived/quota25. The portable chart ZIP has SHA-256 3041ea9f283a0c7260937e5ff9f7f24424f6f6ff1fd8f2402e21e6e1eeb3e9cd.

## Official checker

The standalone candidate instead applies completedCharts directly to OMA.R_SnakeInBox_snake_small_dimensions_R1.hi5 via open private. No private bank or local module is imported by the candidate. Recreate it from this directory with

    python3 standalone.py ../quota25

In a checkout at 26b4f6bc54ca49aa93a9f51111849daac01d9519 stage the two proposed ancestors and the file under proofs/ as listed in inputs.sha256. The ancestors are in checkpoints/q7-terminal/parents and checkpoints/q7-twenty/reductions respectively. Check the hashes, then run from that checkout

    OMA_LINT_BASE=26b4f6bc54ca49aa93a9f51111849daac01d9519 OMA_LINT_MERGED=1 bash tools/check.sh proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.H1.lean verdict.json

Exit 1. The unchanged checker rejected 2,569,063 bytes at the 512 KiB limit before Lean. This candidate needs at least 2509 KiB under the size exception mechanism or a smaller representation. Its flattened source has no official elaboration or axiom verdict. No allowlist was changed. Official ledger unchanged at 17/40 accepted, 23 pending.
