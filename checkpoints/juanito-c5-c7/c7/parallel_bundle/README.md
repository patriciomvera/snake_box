# C7 Parallel Verification Bundle (Prepared for Codespaces / GitHub Actions)

- Source mirror commit: `b208390` (`/tmp/q7-c7-parallel-verify`, public reproducible Store4 pipeline)
- Source PKG commit: `e79ea292835bcf53577e29694057375f16e90225` (`checkpoints/q7-terminal`)
- Official checker commit: `26b4f6bc54ca49aa93a9f51111849daac01d9519` (all 15 pinned objects in `oma-objects.txt`)
- Lean toolchain: `leanprover/lean4:v4.33.1`
- Formal Conjectures commit: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`

## Contents
- `verify-c7.yml.txt`: Plain-text workflow template (NOT placed under `.github/workflows` in `snake_box`).
- `scripts/verify_shard.py`: Shard runner verifying all 15 pinned checker hashes, staging ancestors with the Lean 4.33.1 `.2.val=0` `simp only` normalization, and running `tools/check.sh --batch-lint-only`, `oma_stage.lean`, `lint.py --merged`, and `tools/oma.sh check`.
- `scripts/convert_replay_and_verify.py` & `scripts/run_batch_resilient.py`: Deterministic public Store4 reflective-replay generators from PKG commit `e79ea292835bcf53577e29694057375f16e90225`.
- `oma-objects.txt`: The 15 pinned official checker objects and SHA-256 hashes.
- `shards.json`: Regenerated 20-shard plan for the **1824** remaining unverified C7.H1.H2 leaves (8 already-accepted leaves excluded from the original 1,832 list).
- `cases_ci.json`: Metadata and input lists for the 1824 remaining leaves.
- `pending_candidates.sha256`: Exact SHA-256 hashes of all 1824 converted Store4 candidate .lean files.
- `SHA256SUMS`: Integrity manifest for every file in this bundle.

## Why raw pending .lean candidate sources (~234 MB) are not committed directly
The converted pending leaf proofs are reproducible public sources derived identically to the already-published accepted leaves (no private banks), totaling ~234 MB across 1824 unverified files. To avoid bloating `patriciomvera/snake_box` with unverified files while keeping 100% byte-for-byte reproducibility for Codespaces/CI, this bundle includes the exact generator scripts and exact target hashes (`pending_candidates.sha256`). Regenerating from PKG commit `e79ea292835bcf53577e29694057375f16e90225` reproduces every candidate hash.
