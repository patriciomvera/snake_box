# Lower producer inventory and shared pairing

Base 2fe51c8b031a6399d1a9b74597b62fd2a26f319d. The lower and C3 supplement archives are unchanged. This addendum supersedes their missing-input notes. Use Python 3.11+ in a fresh directory with the files listed by packages.sha256.

    python3 inventory.py Snake-Q7-Two-Crossings-Source.zip Q7-lower-sources.zip Q7-lower-C3-supplement.zip
    sha256sum lower.json lower.sha256 pairing.json pairing.sha256

The JSON files list dependencies in import order. Extract the C2 ZIP into c2/, the original lower ZIP into lower/, and the C3 supplement into extra/ on a large host. Run sha256sum --quiet -c lower.sha256 and sha256sum --quiet -c pairing.sha256 there. Paths in the manifests are relative to those three extraction directories together. The source ZIP and every C2 source hash were checked. All 38727 names are reachable from Q7TwoCrossingsFinal. The previous graph provides 1916 identical sources. The lower graph has 47707 modules before adding the separate shared producer.

## Composition

The lower branch is ApiThree plus ApiFour, applied by lower/face/ApiLower.lean and checked by LowerCheck. The upper branch supplies upperMinimum. The final proof also needs the shared Q7PairAdapter.pairing theorem of type OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1.H1. The join/Bridge.lean source applies pairing_of_exclusions to CertifiedCrossings.q6Cap, noUnfoldedPair26 and noUnfoldedPair25. CertifiedCrossings derives q6Cap from noUnfoldedPair27. ApiParent uses pairing in parentFromMinimum. ParentCheck calls that theorem in fromMinimumClasses. Bound applies fromMinimumClasses lowerChecked upperMinimum to prove verifiedH2.

Keep join/Bridge.lean and the C4 lower/src/Bridge.lean in separate producer trees. The shared producer through ApiParent has 384 modules, with 381 identical overlaps with the lower branch. Their union has 47710 distinct source versions. These counts exclude the public consumer and toolchain imports. The archived pairing audit is recorded separately. The inventory does not replay the bank, prove Linux compatibility or record an official checker verdict. Proof25_000 and Proof25_030 both use set_option maxMem 1700 and bare namespace endings. Preserve the originals and keep any Linux adjustments separate.

## Private transfer

Use a configured private rclone remote with sufficient space. Make a source directory of links to the original six files (absolute symlinks are supported by passing --copy-links to rclone). First run the probe with a new dedicated remote path. Only after a successful authenticated readback, repeat without --probe-only.

    bash stream.sh /path/to/links remote:private/q7-2fe51c8b03 --probe-only
    bash stream.sh /path/to/links remote:private/q7-2fe51c8b03

The script never stages a second archive locally. It refuses changes to existing remote objects and checks the full downloaded stream. The probe was tested with a local directory only. The private ZIP files do not belong in Git.
