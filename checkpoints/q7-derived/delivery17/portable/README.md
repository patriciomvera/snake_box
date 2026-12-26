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
python -B -X utf8 readback.py STAGING OUT R7 R21
lean Fragments.lean
```

Compare OUT/four.json, OUT/R7/stats.json and OUT/R21/stats.json to the records here. Do not publish the scratch directory.

For R7, either use the pinned R7-inputs.zip or restore the private Q7-six-R7-regenerated-LRAT.tar.zst and Q7R7LratCheck.log in STAGING. Extract only exactR7.cnf, exactR7.lrat, cadical.log and SHA256SUMS into STAGING/R7-restored. Keep ExactBridges and SixRules under STAGING. The restored CNF and LRAT match both hashes in ExactBridges/R7/hashes. The archived Lean Std log reports 433083 accepted actions against 53915 clauses. The packager uses the original ExactBridges/R7/root_ids and trim.log, checks the ordered Lean root masks and requires the original goal and all archived frontier hashes. It never invokes a solver.

The readback command needs the extracted ExactBridges for both groups. It checks the archived source, compiled object and log hashes against each .ok manifest and compares the serialized words on disk to the original frontier hashes. It runs Lean on two predicates from each of the first, largest by fragment count and last frontiers per group. This is a sample elaboration. The archived Lean LRAT check was not repeated.

The four C4 bridges take explicit refutations of the precise used roots. Their input order and masks are checked against the archived root_ids, the regenerated link source and all 130 block hashes. The five child statements are extracted from cases.json and compared to Check103. Join.lean uses the Std case split in place of the Mathlib split_ifs tactic and joins those five hypotheses. The refutations and the nine-set coverage at 42242 are still required for a closed public proof. The existing Actions run 51971901580 concerns the two parent reductions only.

For both R7 and R21 the code reconstructs the archive in insertion order and compares every frontier against the fixed JSON. It encodes each nonempty literal position as a 13-bit field. A zero field is padding, since DIMACS variables start at 1. An empty clause therefore remains false. Each fragment is a predicate of the same assignment. Fragments.lean proves the flattening equivalence at that assignment. The generator checks the round trip for every clause and the exact word order at every cut. No clause list or trace is committed.

A fragment of 2,000 characters is not a complete reduction hypothesis. Wrappers require additional room. A single frontier can require hundreds of fragments. The current fragments cannot be submitted directly as two to four hypotheses. No OMA acceptance is implied by the Lean checks or checksums.

## Indexed reduction diagnostic

Use a separate clean sparse checkout of lefttosolve2/open-math-agents at the SHA in checkpoints/q7-terminal/oma-main.txt. Include the paths in oma-objects.txt. The probe checks those file hashes before running and stages local proposed ancestors in that checkout. Use a disposable private checkout outside this repository. STAGING and OUT are the paths used above.

```
python -B -X utf8 probe.py OMA STAGING OUT
```

This diagnostic never dispatches a workflow. The accepted pair6 reduction and projection receipts are checked against their actual sources. The pinned lint runs on the complete proposed sources with their original import lines. The local Lean check imports the exact parent proposition from a small module with Lean 4.33.1 and registers the pinned guard. It uses the same reduction bodies with local imports in place of the formal-conjectures and Mathlib environment. Its guard result checks theorem types only. The official Linux client remains authoritative.

The probe instantiates one assignment per witness. The proposed first hypothesis maps the exact witness to an assignment satisfying the ordered used roots, twelve fixed slots and the full first live boundary. The second excludes any such assignment. The body composes these statements. Both hypotheses remain unproved and exceed the lint limit. The scoped heartbeat option applies to elaborating each large definition. The guard retains its own fixed budget.

Boundary.indexed and Boundary.transfer show how to compose exact finite-index checks for a common assignment. They require an actual table and proofs of the transitions. All 488 archived word lists individually exceed 8,000 characters even before the membership wrapper, roots and fixed slots. The checker allows two to four hypotheses of at most 2,000 characters, bars references to another hypothesis, and disallows additional data definitions in reductions. Consequently splitting the unchanged lists into conjunctions or indexing into a separate local table cannot by itself deliver this reduction. This measurement says nothing about other representations of the proof.

The stored frontier fragments give clause values in order. They omit node numbers, parent references and resolution pivots between cuts. Their checksums cannot supply those omitted proof steps. The original private traces are preserved. No resolution DAG is regenerated by this diagnostic.

## Dependency cuts for the six terminal reductions

The checked-in candidates are the six keys in tails.json. The earlier size diagnostic above describes the full-list approach only. Each new candidate groups the live derived clauses at a backward cut of the archived resolution graph. It leaves three or four real subgoals. No explicit list of CNF roots occurs in a hypothesis. These reductions do not establish the child clauses or earn original ledger credit.

Use the private staging and output from the preceding checks on a little-endian Python host. Keep the scratch directory private. The two DAGs take about 7 GB together. Skip recovery when the recorded immutable arrays are already present. OMA must contain the pinned checker and staged parent chain from the probe, with the two rejected diagnostic candidates moved out of reductions into scratch. The guard433 directory must contain the pinned Parent module from the probe. The C4 parts are expected in OUT and the original manifests in the sibling staging folders.

```
python -B -X utf8 recover.py STAGING OUT R7 R21
python -B -X utf8 tail.py OMA OUT R7 R21 4221 4222 4223 42241
```

Recovery uses the archived LRAT references and no solver. Fixed true slots select the negative parent. If a restricted pivot is missing the surviving parent supplies the clause. An alias inherits that parent's mask and is checked for exact equality. The original final node, all root masks, restricted step totals and final falsified literals are checked. Every stored edge in each selected cone is checked against its exact bit mask. Positive literals become negated premises and negative literals become affirmative premises in implications to False. The generated proof discharges each pivot directly by function application. C6 drops negative literals of the twelve fixed true slots. Child proofs must justify these slot values from the port assumptions. The terminal derivations use no raw root as a subgoal and stop before any input link is required.

The first 512-step derived lists are 4,375 and 2,245 characters for R7 and R21. The smaller terminal cuts instead use only low model slots expressible directly on the original path. C4 uses the final hash-checked archived part of each refutation. Its ordered endpoint and occupied-layer predicates are those of the checked bridge. For each new reduction the full lint input is the public source. The native check substitutes a local import with the same target definitions and uses the pinned guard. Linux verdicts must be recorded separately.

## Complete C4 coverage candidate

Coverage42242.lean is the proof of odd4_delivery42242. Its SHA-256 is 44186fc247de7d955e68a0a1fb5db88ee3195e9b0153602542267a138c474361. The complete file passed pinned lint. Its body passed the unchanged statement guard locally with the imported exact parent and Lean 4.33.1. The axiom report lists propext, Classical.choice and Quot.sound. This is a standalone proof of the coverage child only. The Linux client verdict remains outstanding.

The source uses the archived four-crossing trace and parity lemmas and the existing six-bit packing proof. The parent already sorts the coordinate codes. Reading the three nonzero words in reverse aligns the parent's 4, 2, 1 digit weights with the archive's 1, 2, 4. Lean checks the finite lists and all 108 archived isometries, including their inverse permutations and equality of image sets. No donor exclusion is assumed. The nine target sets have their original order.

For an isolated checker checkout, run the following from this directory with the path to the dedicated q7-terminal directory. Register only when the corresponding workflow group is ready. Stage the proof and its registration in the same push as the new matrix to avoid replaying the old group.

```
python -B -X utf8 stage_coverage.py PATH_TO_Q7_TERMINAL
```

The script verifies the direct parent and ancestor hashes and registers only odd4_delivery42242. It does not edit the workflow. Its output in private scratch was verified on a second invocation. The public proof requires no private files. The separate coverage.py builder is for the original private layout with the two four-crossing ZIPs and the existing OddSource guard module.

## Exact dependencies of the remaining groups

Run python -B -X utf8 dependencies.py OUT against the restored private data. The script tags each original node with the groups that depend on it and counts their reverse dependency closures by following both parents. It reads C4 blocks directly and checks their SHA-256 digests. The saved dependency-counts.json records resolution and root counts in hypothesis order, with a digest of the private membership tags.

Each of the 23 child groups uses every active root in its geometry. The direct archived representations need between 2,469,014 and 6,032,301 resolution operations per group. Each exceeds the 32,768-address space of a single existing compact replay store, before allowing any addresses for input clauses. The 512 KiB source cap applies to these targets. The existing compact replay format uses 17 or 32 bits per operand pair, so simply concatenating the packed blocks is also too large. These are limits of this direct encoding. The high intersection counts in the shared field make independent duplication of the complete dependency closures especially expensive.

## Shared predecessors and conditional transfers

Run python -B -X utf8 factor.py OUT after dependencies.py, using NumPy in the same private layout. Each node has a bit for every registered child using it. Both parents must contain all of their child's bits. This makes the all-bits block predecessor-closed. Each remaining node is replayed once, even when several children use it. The blocks table in joins.json maps each consumer bit mask to its resolution count and number of derived outputs. The lowest bit denotes H1.

The six Join*.lean files are standalone conditional theorems, checked locally using Lean 4.33.1 with lean -j1 -s131072 -DmaxHeartbeats=100000000 FILE. Each #print axioms reported no axioms. The argument f is the model. The next arguments are the directly used roots followed by the derived exports from the shared block, both in ascending archived ID order. The conclusion flattens the registered clause conjunctions in H1 through Hk order. The generator checks each group's clause text against the signed terminal source and checks every residual pivot and resolvent. The caller must supply the model, root links and proofs of the shared exports.

| Geometry | Shared resolutions | Direct roots | Shared outputs | Residual resolutions | Shared conjunction characters |
| --- | ---: | ---: | ---: | ---: | ---: |
| R7 | 6032176 | 54 | 110 | 336 | 6035 |
| R21 | 5925483 | 224 | 415 | 2481 | 26915 |
| 4221 | 2746542 | 120 | 224 | 962 | 12248 |
| 4222 | 2478443 | 126 | 396 | 1578 | 19657 |
| 4223 | 2469014 | 122 | 293 | 2008 | 15616 |
| 42241 | 2570147 | 31 | 140 | 260 | 6625 |

Counting each archived node once would save 63,927,744 repeated operations compared with independent child replays. The transfers check 7,625 residual resolutions for 550 output clauses. The 22,221,805 shared resolutions still need proof packaging. The last column counts only explicit derived clauses joined by conjunction, excluding model and witness definitions. Every such list exceeds the 2,000-character limit for one hypothesis. These helper lemmas carry no original proposition credit.
