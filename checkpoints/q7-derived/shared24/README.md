# 24-edge checks

19/40 accepted, 21 pending. None of the four standalone drafts here has an official verdict. headers.json compares the literal declaration against obligations.json. The official statement guard still has to run.

Quick.lean proves that a partial first run must leave the minimum length of the other run available. At the root, for 24 total edges the two color demands depend only on parity and whether the tail is empty. Thus testing splits 2, 3 and 24 suffices for a necessary condition. With a positive lower bound omit 24. At rank 12 test only 12. C24Far.applyCheck combines the filter with the existing joint recurrence. C3Affine.useAny transfers the marked obligation. T2, T3 and T4 use lower bounds 0, 1 and 12 respectively. The earlier run 51401256480 measures the unoptimized sources at eb34fb6.

Use the Lean 4.33.1 and Mathlib pins in ../../q7-terminal with a warm Lake environment. From this directory run

    export LEAN_PATH="$PWD:$(lake env printenv LEAN_PATH)"
    for m in Quick Sample2 Sample3 Sample4 Eight4 CenterPrefix CenterFirst CenterNode
    do
      /usr/bin/time -v lean -j1 -s65536 -o "$m.olean" "$m.lean" || exit 1
    done

measurements.json records elapsed seconds, peak RSS in KiB and axiom lines for the local modules. Sample checks one donor. Eight checks the first eight including that donor. The Eight2 and Eight3 checks hit a local virtual memory limit of 6553600 KiB. Root checks isolate the first coverage child and hit a local virtual memory limit of 9000000 KiB. No timeout or allocation failure proves a branch. The center draft reuses 116 frontier states and 1228 archived endpoint pairs. Only its prefix, first coverage node and first endpoint check have local audits here. No search data or private imports are needed for these local tests.

## Coverage diagnostics

Run the same measurement loop with Interior Adapters Region Fine. Interior and Region are independent variants of Quick. Interior moves the degree-two capacity check before the first run descends. Region also checks reachable-region capacity in both runs. The extremal_masks_sound audit covers this change. Neither variant completed the first depth-eight coverage child under the local memory cap. Fine imports Region and checks only the first saved depth-nine node at rank 12. Its six allowed masks do not establish coverage for the other nodes. The recorded depth-nine frontier has 348 entries across the three ranks.

Adapters uses the unchanged H2, H3 and H4 definitions from the pinned parent. It checks only the final step from the relevant C3Banks.Ranked statements. No new public reduction, complete proof verdict or ledger change.

## GitHub Actions timing

[Run 51401256480](https://github.com/patriciomvera/snake_box/actions/runs/51401256480) used the three initial drafts. All three diagnostic prefixes timed out at 1710 seconds. The recorded markers are command starts in monotonic milliseconds. They do not certify the preceding blocks. H2 reached r24 and H4 reached r01. H3 reached the donor batch starting at offset 360. The timeout killed the Lake children. The process times and RSS of the wrapper in profiles.json do not measure the peak of the Lean process.

Zero and Zero2 are local diagnostic variants. The singleton case needs a nonempty companion pool even before the first path finishes. The variant retains first-path parity and uses that nonempty test instead of repeated generic capacity tests. Its soundness passed, but the individual local child hit the virtual memory cap. The runner variant at 73eb6c7 keeps the original donor proofs and changes only the coverage recurrence and its soundness argument. For comparison the first three coverage rows in the original H2 prefix took about 276 seconds between r00 and r03 markers.

[Singleton preflight](https://github.com/patriciomvera/snake_box/actions/runs/51408834408/job/158847280957) reached the 225-second diagnostic timeout before the three coverage audits completed. This interval includes the shared declarations, unlike the original r00 to r03 interval. The official step was skipped. No complete proof was accepted in this batch. Keep the 19/40 ledger and all three obligations pending. Do not repeat either job unchanged. Further optimization needs to reduce the cost of covering the normalized heavy path in H2 and H4, and of checking the marked light paths in H3. The H4 donor stage also took about 1484 seconds before the first transfer marker.

For sparse recovery use the branch checkpoint/q7-c3-24-1ba3dc0 and pin the desired revision. Select checkpoints/q7-terminal and checkpoints/q7-derived/shared24. Check the terminal manifest in its directory and the shared24 subset of the derived manifest from its parent directory. Use the pinned workflow for the Linux toolchain and Mathlib setup.

## Depth-nine coverage

The 348 ordered frontier states are taken from the archived table. Sheet2 imports Zero and Sheet4 imports Region. Both check the full node projection by kernel equality against front 9. The two state lists coincide. The attached mask lists differ by rank. DepthNine.lift requires a proof for each node. Route2 verifies every listed mask has an entry in the pinned donor or image list. This lookup alone does not prove donor validity.

N0, Scalar0 and Bit0 compare the same H2 node and list of outputs. The new FastNine.sound lemma proves coverage by visiting the set bits of the free neighbor mask. It allows all six directions, drops the parity guard and carries a superset of possible singleton positions. An exhausted enumeration budget with bits left returns false. Proof9.validAll checks the superset invariant on the whole frontier. Proof9.assemble consumes the per-node results without evaluating the original eM tree again. Only the first node was tested in this comparison. No official verdict. See depth-nine.json for timings and axiom reports.

Prerequisites are Zero and Region. Each derived file uses a separate Lean module for diagnostic replay only.

Local replay in dependency order using the measurement loop above

    Sheet2 Sheet4 Route2 Scalar N0 Scalar0 Bits Bit0 Join

## Shared routing and cost comparisons

The H4 rank-12 list check is partitioned into eight segments. Parts4 proves their concatenation covers every entry after the single traversal exceeded a 8700000 KiB virtual memory cap. Routing.linked still requires the per-node proofs. For H2 the six measured node indices are 0, 1, 2, 3, 100 and 347, zero based. Bit0 uses the literal argument of pass. Each timing includes process startup and imports.

Light replaces the two light-path neighbor loops with bit visits. Light0 and Light360 use donor offsets 0 and 360 from T3. The first matched donor took 11.455 seconds compared with 7.990 for Sample3, so this variant is retained for comparison only. Neither H3 nor H4 has a complete timing margin. No official run was started. The ledger remains 19/40.

Local replay in dependency order using the measurement loop above

    Parts4 Bit1 Bit2 Bit3 Bit100 Bit347 Light Light0 Light360

## Standalone H2 candidate

Standalone9.lean is a diagnostic candidate, pending all node proofs and the official verifier. It keeps the exact archived donors. Prefix9 imports Zero and verifies the named frontier and its side conditions. Glue checks the grouping proof parametrically with node results supplied explicitly. The standalone file replaces these parameters by individual kernel proofs. measure9.py extracts a fixed strided sample of previously unmeasured nodes for timing on the pinned runner. Run it from q7-terminal. This timing step omits the submission theorem.

Local replay in dependency order using the measurement loop above

    Prefix9 Glue

## Linked node proofs and H3 batch

The theorem restRoute in Joined2 consumes the six local H2 kernel proofs at offsets 0 to 3, 100 and 347. The two remaining hypotheses cover 4 to 99 and 101 to 346 inclusive. Joined4 imports Fine and applies the previously checked first rank-12 node, leaving the tail of the frontier. Both give membership in the archived routing list. Donor validity and transfer checks are separate.

Pool.exactN proves equality of the bit population counts and the endpoint-distance-one exclusion pools by color. Pool.same specializes to the three marked ports. Segment360.exclude covers all eight donor pairs at offsets 360 to 367 of T3. It reuses Pool360 and proves the other seven independently. This module does not require a success assumption for offsets 0 to 359. The FastPool variant checks degree and component separation with masks too. It used more time than Pool on the two matched inputs. Keep Pool for further experiments.

Replay after the previous node-costs and depth-nine modules, with Fine imported from the original checkpoint. No full verdict or ledger change.

Local replay in dependency order using the measurement loop above

    Joined2 Joined4 Pool Pool0 Pool360 FastPool FastPool0 FastPool360 Segment360

## Measured H2 nodes

[Runner job](https://github.com/patriciomvera/snake_box/actions/runs/51419219650/job/158883185994) verified 24 additional declarations at offsets 7 + 14j for j from 0 through 23. All returned only propext. The profile used one thread, Mathlib, direct Lean timing and the pinned source projection. The 24 intervals between declaration markers include axiom output and command overhead. They took 155.889 seconds after a 33.276 second prefix. Total process time was 193.67 seconds and maximum RSS was 11523192 KiB. This is insufficient evidence for headroom below the 1800 second official limit. No official run.

The union of local and runner measurements covers 30 distinct node checks. runner-nodes.json records the 318 untested offsets. These are individual kernel checks. restRoute consumes the six local proofs. The 24 runner results need their source declarations in the standalone proof and are not imported as logs. Donor, image and final guard results are separate. To reproduce, use the sparse checkout and pinned toolchain from the job, run measure9.py from q7-terminal, and run Lean on its output as in the workflow. The script selects exactly the 24 original rows.

## H3 affine transfers

Use the replay order below after Quick, Pool and Pool0. Unique360 and UniqueBatch360 are namespaced versions of Pool360 and Segment360 to avoid the duplicate local C3Low.first when combining the saved tests. Use one version only. The four batches are exactly T3 offsets 0 through 7 and 360 through 383 inclusive. Links3.imgs contains every archived T3 image whose donor is in those batches. Links3.covered proves the marked LightExcluded obligation for the resulting masks at any positive rank. Links3.size verifies 63 distinct masks including 32 direct and 31 transferred. These do not establish the rest of the bank or heavy coverage. No accepted complete proposition is added.

Local replay in dependency order using the measurement loop above

    Segment0 Unique360 UniqueBatch360 Segment368 Segment376 Links3
