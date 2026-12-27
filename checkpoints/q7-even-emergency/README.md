# C4 even exact-source checkpoint (not a closed original)

Base: snake_box 423048a028ea262e93d67fce1b4c3bdaa82b5d79. Original fixed ledger unchanged. The package contains 11 new standalone leaf proofs, one genuine four-premise coverage reduction and one standalone proof for its finite routing premise. No action runs were dispatched, no upstream submissions or checker changes were made, and no private trace bank is distributed.

Archived input provenance: Q7-budgets-22-24.zip SHA256 5a7047b8b44396fe3e54e111f04d472a9fc9309eb5c6e7e408d482f937364dad; Q7-000356.zip c34376cdd03f318c075d6edb0bf7a1749f35652292f41f3684c63d1274b7de40; Q7-112256.zip c9bcb6a9bab58056bb473360d8436cad2655c82fcf84f4cf281f308c14798443. Each nested SOURCE.sha256 checked before archived graph reconstruction. The full LRAT DAGs matched the archived root maps and exact terminal nodes. The public leaf files replay deterministic restrictions of these verified resolution DAGs. No new SAT/path searches.

## Candidate status

| Exact key | Source bytes | SHA-256 | Status |
|---|---:|---|---|
| even4_delivery424222111131 | 201520 | d96ad37c2d926562b86d55311a3977bc133b02f56f396c04adfc137d27ebcc6b | source candidate, official pending |
| even4_delivery424222111132 | 284873 | 51445327b6149f9c36084e2a92e19e1da89577033494c08a8b3b289f4911ca17 | source candidate, official pending |
| even4_delivery424222111133 | 181576 | 1cafab949b324b27e5443a445487c41fb1d15fe92751d0e8bd0c97a6868eb0ae | Lean 4.33.1 local exact target under minimal pinned Mathlib imports; official pending |
| even4_delivery424222111134 | 271056 | 368696cdf73f94e14ecfd521bb9347c0259b9ac5c6b67e3e6fd455ef70ef77cf | source candidate, official pending |
| even4_delivery42422211114 | 383750 | ead1673872c163c1eacc7685a185495562508ae63dc9074ca8a2eebcd01f5cb3 | source candidate, official pending |
| even4_delivery424223114412 | 166961 | f9bb5199f5b13c4c59ddd1bd23761f94d5ba7e2238ee8cd9947209410e79895d | source candidate, official pending |
| even4_delivery424223114413 | 128196 | 898fe9e8d5a31eb37bcc80f78789f07c10679cc67c5a0148c83790e71a7ee3e9 | source candidate, official pending |
| even4_delivery424223114414 | 140043 | 0be4b3ea120da614f5aae545ccba24bd7e3438ca42bb3e866c6060d6dbffffe9 | source candidate, official pending |
| even4_delivery42422311442 | 309695 | 9a4f1c5055b14496ba20f96e40e4af4e5312647e91b5fbdf1b1250ef239c1611 | source candidate, official pending |
| even4_delivery42422311443 | 312138 | c4410eb461d7856f77651da057aa56fe261fac8870727f39797463f40e54cd5f | source candidate, official pending |
| even4_delivery42422311444 | 295426 | 25eb3173bff41e01e42d9fdf61647954ce5e8dc8a5d5d43f8d12ea1f2c9fce89 | source candidate, official pending |
| even4_delivery4242244 | 7529 | 84483a5497dd929d3f7d67d9ffa9143bd6d64f3fbed3beca0a5d74ac035ea949 | source candidate, official pending |
| even4_delivery42422441 | 50715 | 6cda2c1410f39f974a3021c1a87465ef4b2ed088de04ea347a7596e268588a2d | source candidate, official pending |

The 30 original missing public targets consist of 17 under 000356, 12 under 112256, and one coverage target. Eleven now have source candidates. The new coverage reduction includes all 161 retained rows and all 23 orbit classes (15 existing + eight historic donors). Its H2/H3/H4 require the eight donor exclusions; those remain open for public delivery. Eighteen broad membership-case targets remain unresolved under the source limit. None of these are counted as new original completions.

## Replay

The checker is pinned to 26b4f6bc54ca49aa93a9f51111849daac01d9519 and toolchain Lean 4.33.1. Exact proposed ancestor bytes are included. Use a dedicated prepared FC environment per runner, and verify the complete package SHA256SUMS. From this directory:

    GROUP=even4_delivery424222111133 bash check-leaves.sh check /path/to/independent/checker-work

Run one exact case per process/work directory, with separate copies of the pinned FC environment or independent workers. Resume only missing checks. check-leaves.sh lint can check staged ancestry without full Lean proof evaluation. Refer to validate.py and checker logs for exact acceptance.
