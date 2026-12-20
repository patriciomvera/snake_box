# Q7 application and replay

## Run the full local check

Use Linux x86-64, Lean 4.33.1 on PATH, Python 3.11 or newer, GNU tar, zstd, unzip and Bash. Download the consumer ZIP, BoardMath.tar.zst and Q7-H2-SHA256SUMS to one directory. The producer kit is optional for this check.

    set -euo pipefail
    grep -E '  (Q7-H2-local-final.zip|BoardMath.tar.zst)$' Q7-H2-SHA256SUMS | sha256sum -c -
    unzip -q Q7-H2-local-final.zip -d h2-consumer
    cd h2-consumer
    bash replay.sh ../BoardMath.tar.zst

This extracts only the pinned Mathlib files to a fresh directory and verifies their hashes. It uses a second empty directory for Lean. The paths are printed. To reuse an existing verified copy instead, run

    MATH_ROOT=/absolute/path/to/bobjs bash verify.sh

To check just the three higher minimum classes and their joint conclusion, without Mathlib, run

    bash verify.sh --high-only

The last command stops at upperMinimum. The full entry point also requires the lower and parent interfaces, the upstream statement guard and the exact checkedBound axiom report. Missing inputs or failed checks return a nonzero exit code. A successful full application prints

    checkedBound : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50
    'checkedBound' depends on axioms: [propext, Classical.choice, Quot.sound]

## What is checked

The consumer compiles the higher minimum split and geometric proofs from source. It checks typed applications of 16 group statements for five and 12 group statements for seven. Six uses its checked proof of the entire case. It checks the six-input highWithForks application and the separate application of the three minima. These are minimum-axis propositions. The final application has no minimum assumption. It uses the original reduction through parentFromMinimum, which also handles the bottom of the range.

For the lower minimum, throughThreeApplication uses noFour. The split keeps the C3 object called LowClosed separate from a later aggregate with the same name. See lower/JoinLower.lean, lower/ParentCheck.lean, lower/Bound.lean and lower/AuditBound.lean. The generated higher files come from makeAssembly.py and source/replay.py.

The replay uses ordinary Lean and the included compiled interfaces. It does not require the original 95 GiB higher bank. Inspect.lean checks that the supplied interfaces carry theorem bodies and rejects newly declared axioms. This inspection is not a kernel replay of the imported banks. The earlier checks of those banks and the corresponding interface producers remain dependencies. Their reproducibility requires the pinned original inputs. See lower/replay-root.md and the separate Q7-bank-producers.zip. No solver is needed by the consumer.

## Scope of the result

The local PublicSlice copies the four definitions and R1.H2 from the pinned public sources. See source/UPSTREAM.lock and lower/check-upstream.py for the exact checks. The R2 split comes from proposal 326128, pinned by source/replay.py. The source subdirectory is the earlier standalone reduction package. Its check.sh only covers the reduction layer. Use the commands above for the assembled result.

This is local Lean verification. It does not establish acceptance by the official Left to Solve checker. The complete pinned upstream Mathlib build and public proof dependencies are separate requirements. Do not submit this ZIP as a public proof file.
