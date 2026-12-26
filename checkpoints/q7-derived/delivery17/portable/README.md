# Portable Q7 delivery checks

The fixed ledger remains 28/40. This directory contains local Lean checks and reproducible packaging code. There are no official checker receipts here.

Use Python 3.11 or newer in UTF-8 mode and Lean 4.33.1. Run from this directory. STAGING is the directory with the extracted Q7-xxxxxx folders and R21-inputs. OUT must be a dedicated private scratch directory outside the checkout. On Windows use Python 3.13 and an NTFS scratch disk.

```
python -B -X utf8 four.py STAGING OUT
python -B -X utf8 bridges.py STAGING OUT
python -B -X utf8 join.py OUT
lean -j1 -s65536 OUT/Join.lean
lean -j1 -s65536 OUT/4221/Bridge.lean
lean -j1 -s65536 OUT/4222/Bridge.lean
lean -j1 -s65536 OUT/4223/Bridge.lean
lean -j1 -s65536 OUT/42241/Bridge.lean
python -B -X utf8 six.py R21 STAGING OUT/R21
python -B -X utf8 six.py R7 STAGING OUT/R7
lean Fragments.lean
```

Compare OUT/four.json and OUT/R21/stats.json to the records here. R7 requires the pinned R7-inputs.zip in STAGING. Do not publish the scratch directory.

The four C4 bridges take explicit refutations of the precise used roots. Their input order and masks are checked against the archived root_ids, the regenerated link source and all 130 block hashes. The five child statements are extracted from cases.json and compared to Check103. Join.lean uses the Std case split in place of the Mathlib split_ifs tactic and joins those five hypotheses. The refutations and the nine-set coverage at 42242 are still required for a closed public proof. The existing Actions run 51971901580 concerns the two parent reductions only.

For R21 the code reconstructs the archive in insertion order and compares every frontier against the fixed JSON. It encodes each nonempty literal position as a 13-bit field. A zero field is padding, since DIMACS variables start at 1. An empty clause therefore remains false. Each fragment is a predicate of the same assignment. Fragments.lean proves the flattening equivalence at that assignment. The generator checks the round trip for every clause and the exact word order at every cut. No clause list or trace is committed.

A fragment of 2,000 characters is not a complete reduction hypothesis. Wrappers require additional room. A single frontier can require hundreds of fragments. The current fragments cannot be submitted directly as two to four hypotheses. No OMA acceptance is implied by the Lean checks or checksums.
