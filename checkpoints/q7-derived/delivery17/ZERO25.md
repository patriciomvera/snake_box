# Complete staged proof of C3.H2.H2

Use audit17.py as in README.md to verify the 21 official receipts and generate the four ordered phases. All proofs use the standard limits. No exception or external Q5 bound is needed.

The join uses classification, endpoint checks and transport. Endpoint groups contain 8, 7 and 7 targets. Normalization excludes zero flips by incidence counting. The one through four flip classes cover 224, 312, 1519 and 2473 archived rows, respectively. These rows serve one original proposition. Ancestors must land unchanged before submission.

# Local checks for C3.H2.H2

These five diagnostic sources use Linux Lean 4.33.1 with the pinned Mathlib cache. In an empty directory with just the five sources, run

    export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
    ulimit -s 65536
    for k in SoloAtlas SoloLink ZeroJoin Ends0 BankSample; do
      /usr/bin/time -v lean -j1 -s65536 -o "$k.olean" "$k.lean" || exit 1
    done

SoloAtlas rules out zero flips of the 25-edge run even with the separate isolated vertex. The incidence bound allows eight extra incidences at its projected site and one at each neighbor. The total is at most 64 + 40 + 8 + 5 = 117, below 135. SoloLink checks the classifier conditional on coverage and the per-row occupancy certificates. It reuses the archived donor transfer and no longer needs a Q5 theorem. ZeroJoin is conditional on that classifier and three endpoint groups. Ends0 covers the first eight of 22 targets. BankSample checks only the first of 4528 rows. No official credit.

zero25-cost.json records seconds, peak KiB, SHA-256 and the axiom reports. The two endpoint groups still to package contain seven targets each. Full coverage requires both the 3275 regular and 1253 additional rows. The 617 archived table declarations can be partitioned in order without splitting a declaration.
