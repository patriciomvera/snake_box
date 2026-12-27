# C4.H2.H2 original submission index

The root is odd4_delivery0. This index joins public packages at the exact revision recorded in index.json. Nothing here runs CI or changes the checker. A complete submission needs the entire root tree and a matching successful official verdict on each node. The current source snapshot covers the root. Official receipt reconciliation is incomplete.

To rebuild, fetch the revision and the three external evidence commits in receiptRefs (including their blobs) into a local snake_box clone. From the repository root run

    python3 checkpoints/q7-derived/odd422-submission/assemble.py SOURCE_COMMIT > reconstructed.json
    cmp reconstructed.json checkpoints/q7-derived/odd422-submission/index.json

A suffix is the ordered list of H indices below the root. The first two staged files are initialParents in the order given by cases.json for odd4_delivery0. Each child inherits its parent's ordered inputs followed by that parent reduction. The verifier compares every path, Git blob identity and SHA pin across package boundaries, follows every H1 through Hn, checks exact target identity, and rejects orphan or duplicate rows. To select the package, use the matching nonzero root prefix, otherwise package 0. Its exact target and ordered file list are in that package's cases.json under odd4_delivery plus the suffix. The chain digest starts with SHA256 of concatenated raw parent digests, then hashes the previous raw digest followed by each raw source digest through the node itself.

missingSources lists the entire unpublished frontier with its expected target and ordered ancestor digest. firstEvidenceGaps stops at the first uncovered node per path. Unreconciled means absent from these pinned evidence sets and must be reconciled with newer checker output before scheduling. It never means permission to rerun. The 4214 historical job-status records and the 4214-audit entries are tracked separately from individual raw verdicts. Codespace evidence checks the candidate pin and staged ancestor success. The registered and native evidence also compare all supplied input hashes. Git tree and manifest identities bind candidate bytes, without implying kernel acceptance. The assembler never awards official closure or ledger credit.

## Verified parent reuse

Only genuine new reductions with two to four required hypotheses may carry common proved lemmas. Place them in the earliest unaccepted common ancestor under 524288 bytes, with each hypothesis at most 2000 characters. Keep only H definitions and proved theorems in the reduction. No other data definitions, structures, abbreviations, aliases or dummy splits. Import only the immediate required parent and optional Mathlib. Reuse helper proofs transitively. Freeze accepted ancestors and completed source lineages. No mathematical search or checker changes.

The converter stream/reuse.py factors partition, subsetCount and ReplayFast.lsb_pow2 from the archived geometry template. The five new root reductions retain the complete existing H statements. Their terminal descendants omit these exact proof bodies. Two formerly private lemmas become visible in their existing namespace. Bodies dependent on geometry structures or the Store4 datatype remain local. Roots already assembled when reuse was introduced keep their previous bytes. Local Lean 4.33.1 checked the factored theorem bodies and a child with the exact 4222241 parent proposition via Std. This test does not establish the official ancestor, guard or Mathlib verdict.

Large JSON metadata files exceeding the single Git transport limit are stored as ordered plain-text parts. Run python3 restore-index.py once in any package containing that script before using check-leaves.sh. Reconstruction checks SHA256SUMS and refuses to overwrite mismatched files. The submission index reads the exact same parts directly from Git. No Lean files are split for transport.

## Packed source conversion

The stream directory at checkpoints/q7-derived/odd422-converter includes pack_c7.py, identical to the pack-existing-store4.py blob from 74eeb4a85b90e2f3b5fcb535b7c0a8fca66d4b9d. The adapter selects depth six. It preserves the ordered 60-bit words after the original conversion's dead-store elimination and records the SHA-256 of the concatenated little-endian eight-byte words in each packed node. The terminal proof file declares the decoder. Ancestor reductions contain only their H definitions, main and proved helper lemmas.

For 42224 and 42233 retain the existing stream.py trees. For 42234 use stream-packed.py from its private group directory with arguments ../../inputs 42234 and the same private Q7-four-C.zip input. The 42234 converter measures the encoded source before deciding on occupancy cuts. Intermediate text in the private scratch directory can exceed the source limit. All three groups use lint-packed.sh GROUP in the stream directory and seal.py GROUP after lint completion. Only the resulting capped final source and public indexes are candidates. No archive or SAT search is required to check the published candidates. Completed historical archives retain their immutable encodings.

The exact 422241321111133 terminal with candidate SHA-256 10d5e98f74457f4f48ede92d20c9ec177e90de1d747533bdba35db2603685b4e used a depth-six group. A local Lean 4.33.1 test with Std, the direct parent proposition and imported helper proofs reported only propext, Classical.choice and Quot.sound. That test does not replace an official receipt.

## Recovered evidence

Fetch the recovered evidence commit listed under receiptRefs as well. The assembler matches the 4212 and 42113 historical job records to the exact ordered Git blobs. It replaces only the two failed historical gates with their retained successful raw receipts. For 42221 it checks the full ordered digest and source pin against the completed runner assignments. The 57 raw verdicts, three partial records and twelve completion-only records are distinct categories. Do not repeat these jobs to compensate for incomplete log retention.

## Final source frontier

The source-complete commit is 7d923865ba31ab4b2c13bf9c09027958fac3e0a2. Assembled from the registered root and the thirteen exact original gaps, the tree has zero unresolved source links. Each terminal and reduction still requires corresponding accepted evidence. The 42234 emitter's largest final source is 521979 bytes. Its largest distinct exact replay is 65211 resolutions in 514695 bytes. Neither measurement is an official resource verdict. The raw-verdict reader separately verifies the exact Lean target, arity, guard and theorem-specific axiom list. Treat the evidence set as a snapshot and check newer or active jobs before running any candidate.
