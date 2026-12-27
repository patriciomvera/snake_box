# Shared exact proof-delivery emitter (C5/C7)

This is reusable **source-format tooling**, not a new mathematical proof search. It consumes the exact already-generated public Lean proof source and re-encodes the same archived resolution actions and original root proof terms. The unchanged official checker remains the acceptance criterion.

## One reusable library

- `shared-emitter.mjs` pinned at `1607d68e78f6cd7763fc746e9f71a4e3021aac5b` SHA-256 `64a55a9b2832f6a80bc120fc4209df2eba21fb6b462814b25115a574a521fa99`.
- Exports `decodeExistingProgram`, `convertCorrectedC5Leaf`, `convertC5Leaf`, `packExactC5Subtree`, `parseExactRootClaims`, `buildSharedRootBank`, and the exact Lean engine/helper source strings.
- `convertC5Leaf` handles the three exact public C5 source families only: validated Sinz header, non-Sinz 313, and accepted shared-theorem root314 lineage. Pass exact existing source SHA and prior deterministic mask/header repair metadata. Do not adapt a different physical root model silently.
- Use [the source-only complete subtree materializer](https://github.com/patriciomvera/snake_box/blob/f89928de0318e8baf2249c5b37ccc0375af4af59/checkpoints/q7-derived/c5-square-closure-audit/shared-root-bank-packing/pack-existing-subtree.mjs) with pinned V4 cases, manifest, and selected exact plan. It verifies the entire old-tree partition, ordered original and actual ancestor digests, source SHA, exact converted leaf SHA, packed candidate SHA, ≤512 KiB and ≤65,000 original resolution actions; no accepted/live overlap.
- Existing older immutable emitter/runner copies remain as evidence of actual source provenance. For new packages, import this shared library rather than copying implementation.

## Actual kernel evidence

- Juanito's original 15-bit `ReplayFast` / `packedGroup` measured **85,174 actions**, 512,980 bytes, unchanged official checker accepted in 126.05s, ~11.3 GiB peak: [74eeb4a8 compact emission and exact measurements](https://github.com/patriciomvera/snake_box/tree/74eeb4a85b90e2f3b5fcb535b7c0a8fca66d4b9d/checkpoints/juanito-c5-c7/c7/compact_emission).
- C5 existing heap keys reach 32,767; widen only token fields from 15 to 17 bits / words60→68, preserving the exact `ReplayFast.Prog` soundness theorem structure, existing root claims and original ordered mask/action results. Generic modified engine [actual Lean4.33.1 audit](https://github.com/patriciomvera/snake_box/blob/dbff5d680f67bf8ceac326efcda80b012f2be8b6/checkpoints/q7-derived/c5-square-closure-audit/root32-store4-format/engine-17bit-check.lean): permitted three axioms.
- **Actual complete C5 3131111111 proof subtree:** previous OOM at the exact same target on 32GB, 21,971-action packed replacement accepted on ordinary32GB; Lean106.04s, total337.96s; both final terminals accepted, all23 real proof nodes closed. [Recursive exact receipt audit](https://github.com/patriciomvera/snake_box/blob/1ed5506454b86f24933e16caac816644f215fc97/checkpoints/q7-derived/c5-square-closure-audit/3131111111-FULL-ACTUAL-CLOSURE.json).
- **Actual complete C5 312121 proof subtree:** final compact14,535/18,059-action terminals, Lean82.49s/97.45s, both accepted; all15 nodes closed. [Recursive exact receipt audit](https://github.com/patriciomvera/snake_box/blob/b3e553b96ba09127f3a8953ebe06a24b2179496b/checkpoints/q7-derived/c5-square-closure-audit/312121-FULL-ACTUAL-CLOSURE.json).
- Additional C5 root314 exact shared-theorem ancestor lineage compact candidates previously OOM have now actually accepted; immutable individual receipts in `root314-shared-theorem-variant/live-receipts`. Not a claim every candidate passes.

## Shared root bank (new direct whole-subtree source format; full gate currently pending)

- [`rootMap_claims` actual stock Lean proof](https://github.com/patriciomvera/snake_box/blob/443d189a6c56479909d72b22435f2a6c665ae163/checkpoints/q7-derived/c5-square-closure-audit/shared-root-bank-packing/root-map-check.lean) has only `propext`.
- Deduplicate only exact (original root mask, original Lean root proof subterm, identical binder signature) pairs. Encode the **exact** original store tree as indices into one shared bank. Independent decoder roundtrip reconstructs every original root claim; unchanged soundness theorem replays original operations. Concatenate original parent main proof bodies with reversible namespace renaming, one exact `OMA.solution`, and deduplicate only byte-identical global coord theorem declarations.
- [First exact direct parent source](https://github.com/patriciomvera/snake_box/blob/9258f3f21ad7121be005ad5442ef6a0f558eb9fe/checkpoints/q7-derived/c5-square-closure-audit/packed-shared-root-bank-3121121111/proof.lean) replaces two heavy siblings and original parent main (3 old nodes) in 497,020 bytes, 27,272 existing actions; full actual unchanged checker currently pending. Do not claim memory success for this whole-subtree mode until receipt.

## Compatible C7 occupancy-projection work

Juanito's [provisional TripleA shared occupancy projection emitter](https://github.com/patriciomvera/snake_box/tree/b8febae06521b5ccfaba81ba517fcba26d473cc7/checkpoints/juanito-c5-c7/c7/tripleA/tools/emitter_provisional_v0) is a distinct physical-model source adapter (emitter SHA starts 588c71a2, five files verified). The later [KNOWN_GOOD v1 checkpoint](https://github.com/patriciomvera/snake_box/blob/c13d0ae334329102f5280c6222e9c038cc39e57c/checkpoints/juanito-c5-c7/c7/tripleA/tools/KNOWN_GOOD.md) now has two actual unchanged-checker accepted 0-/1-step leaves (17/17 files SHA-verified), validating that exact physical peel bridge; the heavy 56k replay candidate is still pending. Reuse compatible exact projection/Store4/packing architecture only; do not substitute TripleA-specific physical root/slot map into C5 or another geometry. Keep one shared generic implementation per actual compatible encoding and propagate measured checker successes, never inferred validity.

For the separate C6 explicit `Sat/merge/Holds/grow` representation, use the [exact-compatible theorem-only replay extractor](https://github.com/patriciomvera/snake_box/blob/86bf4fbad4b80a29a578487b2820a80ff6b32d7b/checkpoints/q7-derived/c6-existing-originals/extract-opaque-replay.py). It reproduces its V5→V6 source conversion byte-for-byte; actual V6 official checker remains pending. Do not apply it to Store4 or another representation without a separately exact compatible adapter.

## Acceptance rules

Exact original target, genuine parent hypotheses, original pinned OMA checker `26b4f6bc54ca49aa93a9f51111849daac01d9519`, Lean4.33.1, only allowed axioms. Do not modify checker or accepted ancestor source. Keep provenance, raw receipt, exact source and ordered ancestor hashes; only actual checker-accepted exact complete proposition closure advances the fixed40 ledger. Do not launch already accepted/live targets. No private certificates, credentials, or new combinatorial search in this library.
