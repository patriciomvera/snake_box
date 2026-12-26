# C6 clause boundaries and C4 odd handoff

This is delivery evidence only. No new credit on the fixed 40. The unconditional local proofs and private input pins are in the sibling local-joins directory.

For R7 and R21 run the following with Python 3.11+, with private R7-inputs.zip and R21-inputs.zip restored under /workspace/higher/resume/next/ExactSix. Use a separate scratch copy of this folder and keep the two existing JSON reports for comparison.

    sha256sum --quiet -c SHA256SUMS
    for k in R7 R21; do python3 -u cut102.py "$k" || exit 1; done
    sha256sum --quiet -c SHA256SUMS

This replays archived references without invoking a solver. It checks both ZIP hashes, exact root masks, final node indices and empty conclusions. The fixed slots are the two occupied layers and the double-column indicator at each of the four specified ports. The restricted conclusion uses only literals falsified by these assignments.

The boundary reports describe the live node IDs in archive order. Each clause is represented by the sorted positions of its bits in 13-bit fields, printed as one decimal numeral. The character count includes list punctuation and excludes the statement wrapper and slot numbers. It retains referenced roots and aliases. These are measurements of this specific handoff, not lower bounds for other proofs. At step 512 the R7 and R21 lists require 11505 and 9119 characters respectively. Directly passing these lists to the next reduction exceeds the 2000-character hypothesis limit in tools/lint.py at 26b4f6bc54ca49aa93a9f51111849daac01d9519. The checker was not modified.

Check103.lean checks two C4 odd bridges on the exact 422 statement with the two bodies concatenated under narrow Mathlib imports. Run lean -j1 -s65536 Check103.lean in the pinned Lean 4.33.1 and Mathlib environment. Compare the whitespace-normalized axiom lists against Check103.audit. The first branch isolates 003456, 013446 and 123444. The second isolates 344456. Its other child needs the odd orbit coverage excluding all nine normalized sets. The private nine-donor proof already handles that parent locally. These bridge checks do not certify any of the four standalone exclusions.
