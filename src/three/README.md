# Crossing 3 recovery

This directory contains partial Lean proofs and a separate historical assembly. Neither the complete crossing nor H₂ has a fresh audit here. See [integration status](../../docs/h2-integration.md).

## Verified 25-edge family

Heavy25Closed proves `SnakeQ7Assembly.crossing3_heavy25_blocked : SnakeCross3Completion.LowerTotalBlocked 25`. The rank manifest in ranks.tsv covers ranks 0 through 12. LowClosed checks all 33 shared stems at ranks 0 through 8. The four higher ranks each have a separate root proof. The two lists coverage.tsv and low.tsv identify direct and transferred exclusions. Membership in either list alone does not imply that a physical witness can reach a row.

The historical Cross3Near25Complete module is unnecessary for this proof. Do not import it alongside Heavy25Closed because they use the same theorem name. The historical probes below describe the old chain only. The remaining local crossing-three assembly requires LowerTotalBlocked 24, Partition26, SingletonBlocked and BalancedBlocked.

## Reproduce the checked modules

Use Linux Lean 4.33.1 and the external Higher-base.zip. Its four raw parts are listed under five/ in manifests/available.sha256. If needed concatenate those parts in order 001 through 004. The script checks the joined archive, compiles in isolation, and imports the compiled modules in fresh processes. It leaves the build directory at the printed location. Allow memory for a kernel check with a 9000 MB limit.

    bash src/three/check.sh /path/to/Higher-base.zip

The original six checked modules come from the recovery supplement with SHA-256 2348db8d876600a63005d94b4b63a42520d91f8700abf20c9bf01b7f1822ccfa. The audit transcript is in audit.txt. No private cache is distributed here.

* Cross3Lengths reconstructs the original four-run length argument from recorded source. Cross3Assembly retains the classification proof through the historical line 159, exposes windows and omits a separate catalogue classifier. It takes five premises.
* RankedBanks proves a reversal and two conditional reductions to ranks 0 through 12. PortColor reconstructs the capacity proof and excludes one ordered row at rank 5. The direct predicate is LightExcluded.
* Region and MaskCheck check two recorded 13+12 branches under the specialization of branch25 at short length 12. One gives an empty list. The other bounds the output by twelve values. These are local checks only.

## Ordered rows for both totals

C3Geometry generalizes the normalization in ForestExtremalGeometry from 26 edges to a variable total. WindowRows transports both opposite runs by the same isometry, preserving their separation and the three ordered contacts. The support equality includes both ends of each heavy run. At total 24 the tie condition bounds the opposite rank. At 25 the opposite rank is unrestricted.

Lean checks C3Rows.lower_of_remaining. For either total, this theorem requires C3Rows.Remaining for each rank through 12. It removes rows with no feasible length split under endpoint parity and joint color capacity, and applies the existing row168 proof at its exact mask and ports. It supplies no exclusions for other surviving rows. The historical assembly still needs its proof banks.

## Recover the original libraries

The historical directory contains only the final source from the recorded edit at f4ae0738d0a376a87ea32489b69d961e440451a8. Its hash matches the assembly source pin recorded in docs/h2-integration.md at 9f43c5a42a958d8190c4602e953621b281b1ada3. It requires Cross3Heavy24Closed and its historical dependencies. Keep the original module tree isolated from the replacement modules in checked/.

Imports.tsv lists direct imports from recovered listings, including sources absent from this checkout. It is a recovery aid and does not certify a complete dependency graph. ARCHIVES.sha256 lists the seven original candidate inputs from the 84fd57bc9 backup manifest. They predate the later ranked closures. Verify the files you have before extraction. The original export assigned the repository build directory to proof-workspace, the separate case-3 scratch bank to earlier-crossings and late changes to final-seals.

With the restored historical module directories on LEAN_PATH run the following from this directory.

    bash probe-banks.sh
    lean historical/Cross3Complete.lean

First check Cross3Near25Complete and its Near25P12Catalogue and Near25LightSharedSchedule imports. For 24 the last assembly imports Cross3Heavy24Assembly and Rank24ThreeClosed. A proof of a single rank or a recorded prior audit cannot replace these imports.

## Saturated color classes at total 25

Run `python3 src/three/make-stars.py` to reproduce the candidate entries. The input is the twelve values in MaskCheck and six literal candidates from Near25P09Inventory. No completeness assumption is made about either list. The normal check script verifies the stored entries independently.

For the opposite 23 edges at least nine far sites of each color and nineteen in total must remain available. Saturation tests whether deleting a site violates these bounds. Three such forced neighbors forbid a vertex in the union of the two induced runs. StarRows checks twelve certificates. Each excludes six orders by permuting the capacity test alone. The 72 statements include orders that need not satisfy Marked. Rest25 retains every other qualifying row. The full reduction lower25 is conditional.

## Local 25-edge ledger

The fixed scope contains the twelve mask values from MaskCheck and six candidate masks at rank 9. EndpointCover proves that all three marked ports have at most one neighbor in the mask. LocalLedger checks 432 ordered candidates, 330 after the necessary capacity test, and 186 after both certificate sets. Components proves that the second and third ports lie on one component, leaving 62 rows in residual.txt (mask, x, y, z). This is an upper bound on reachable orders within the scope. The mask inventories do not establish global rank coverage.

Use `python3 src/three/make-stars.py --trees` for the second certificate set. A node branches on which vertex of a three-edge star is absent. The checker requires all four children to close, with capacity tested after each sequence of deletions. The clean check compares the emitted residual against the saved list.

## Closed local shard

All 62 rows in residual.txt are now checked. The file is kept as the input to JointA through JointE. Joint23 proves that any legal opposite pair is accepted by the recurrence, which carries forward forbidden adjacencies and counts the available sites against the combined remaining length. LocalClosed proves that the list tested is exactly the local residual. C3Joint.local_exclusion excludes every marked row on the 18 masks.

C3Joint.stem12_closed connects the twelve rank-12 mask values to the exact saved depth-eight stem with five edges left on the long run. This theorem is unconditional for that stem. The later Rank09Closed module supplies exhaustive coverage for those six rank-9 candidates. C3Joint.lower requires Outside for each rank, covering qualifying masks outside the fixed scope.

## Depth-seven parent and expanded bank

C3Stem.parent_closed covers the complete 13+12 branch after the long prefix 0,1,3,7,15,14,12,28. The exact state and available mask are in Siblings.lean. Its successors end at 29 (the saved stem), 24 and 60 (empty), and 20 (23 checked supports). Child numbers are vertex IDs. C3Stem.bank_closed covers all 42 distinct masks in the expanded 25-edge bank, including the independently reconstructed first historical light mask. The remaining premise is Outside25 at ranks 0 through 12. No other rank inventory is assumed complete.

For 24 edges C3Extra.rank5_mask_closed checks every marked order on mask 9683467679614196289 at rank 5. The other rank-5 masks remain outside this result.

## Affine transfers

coverage.tsv maps each support to its direct donor and audited theorem. The rank column is a diagnostic obtained by following the component from zero. C3Affine.covered works for any rank that satisfies Marked. The proof transports the entire support and both light runs by the same bijective isometry, retaining the three ordered contacts. Only the search for a donor reads a path backwards. The transfer never swaps the three contact roles.

The checked bank has 138 distinct supports. There are 42 earlier proofs, 30 further direct checks, and 66 transfers. The check script also runs verify-affine.sh to reconcile the public manifest with Lean data. Gap s is the remaining predicate after this bank is applied. Coverage of all roots is a separate obligation.

## 25-edge ranks

See ranks.tsv for the remaining obligations. Rank12Closed proves Outside25 12, Remaining 25 12 and C3Banks.Ranked 25 12 without a bank premise. RankFront covers the normalized root by 33 depth-seven states. The saved parent uses C3Stem.parent_closed. The other 32 stems have separate kernel checks, including empty branches. No inference about a rank follows from its candidate mask count alone.

Rank09Closed proves coverage of rank 9 by the six previously excluded masks. The proof checks all 33 stems without any new light-side search.

Rank10Closed and Rank11Closed separately check the normalized roots for 15+10 and 14+11. Neither rank requires light-side search.

## Shared coverage for ranks 0 through 8

SharedLow collects supports at every eligible stopping point of the longer run. When r edges belong to the short run and n remain on the long one, the common traversal has r+n steps left. It includes the leaf at n=0 and uses the original joint budget test to cover longer extensions. The traversal need not preserve the exact short rank of every returned mask. The exclusions hold for any matching Marked witness.

low.tsv maps the 33 direct donors and 33 checked affine transfers. The ranks are descriptive, as in coverage.tsv. C3Low.covered excludes all marked orders on that bank. C3Low.low_front proves the reduction to the same 33 depth-seven stems for each lower rank.

## Reusing the 19+5 proof

C3Affine.transferAny is independent of the totals. Reuse24 checks both coordinate normalizations of the rank-five donor against all 64 columns. C3Reuse24.rank5_transfer covers 15170978375893569675 and 5839803624233141387 via 9683467679614196289. C3Reuse24.remaining24 still requires all eligible masks outside this bank at rank 5.

## Shared traversal for total 24

For every short rank from 0 through 12, `C24.low_front` routes each mask in
`C3Rows.masks 24 r` to a depth-nine node with 15 edges left across both runs.
The traversal tests the joint budget before extending the long run. It can
also stop at any eligible short rank. Membership in the resulting list alone
does not certify the rank or exclude the mask. The finite lists and their
light-side exclusions remain separate obligations.

With the checked dependencies through RankFront on LEAN_PATH, replay only
this reduction from src/three with the following commands.

```bash
set -euo pipefail
cd total24
out=$(mktemp -d)
export LEAN_PATH="$out:$LEAN_PATH"
lean -j1 -o "$out/Total24.olean" Total24.lean
lean AuditFront24.lean | diff -u front.audit -
```

### Depth-nine coverage checkpoint

The 87 files `Total24Stem00.lean` through `Total24Stem86.lean` contain
four proposed coverage proofs each, numbered 000 through 347. This is a
source checkpoint. Inclusion here does not establish that every file passed
Lean. Each check tests containment of the collected masks in its local list.
Connecting the lists to the full frontier and excluding their marked witnesses
are separate obligations.

From `total24` with the dependency path set as above, check one file with
`lean -j1 Total24Stem00.lean`. Each file prints the axioms of its four proofs.
