# 001247 public verification kit on hold

No HF launch or kernel verdict. Coordinate allocation and deduplicate against accepted and running work first. Public-only inputs are pinned at 5ac365ead0363807c43388f33e3ecba97e803861, with unchanged OMA 26b4f6bc54ca49aa93a9f51111849daac01d9519 and Lean 4.33.1. The 70 files passed static lint with the exact proposed ancestors. A shared theorem bank belongs to the genuine four-child reduction. The 45 larger replay terms use bounded blocks with identical decoded tokens, at most 14,920 resolutions per block. The other three terminals retain their collective sources. Maximum candidate size is 518,278 bytes.

## Selection and dependencies

The 24 disjoint shards in kit/scope.json follow 12 levels, at most four gates per shard. Start with l00s01 after allocation. Higher levels require complete receipts for every descendant of each selected join. Do not repeat successes in a partially failed shard. A partial shard requires a new restricted selector. No active job can be detected from an offline receipt file alone.

Runner SHA-256 3f2eeb8f8f71b02aa6df49fba974fae9152a7ac9e9b98c47dc769b192e089d94. Dry selection only checks source pins and order. All 24 local dry selections and the largest first shard from the immutable public remote have been exercised.

    VERIFY_ONLY=1 bash run.sh l00s01 0

A separately allocated worker needs an amd64 Debian-compatible environment with Python 3.11+, dpkg-deb, curl, git, tar, gzip, gh, bash and public network access. Do not forward credentials. Use an empty JSON object as the initial audited receipts file. For subsequent levels use receive.py on all complete distinct successful raw logs, including their Q7_LINEAGE lines. Preserve full stdout and stderr outside the limited log tail. Pass the absolute file path as AUDITED_RECEIPTS. The second argument is numeric.

    set -o pipefail
    AUDITED_RECEIPTS="$PWD/accepted.json" bash run.sh "$SHARD" "$ALLOCATION" 2>&1 | tee "$SHARD.log"
    python3 -B receive.py l*.log > next.json

Debian GNU time 1.9-0.1 amd64 and its native executable are hash-pinned in run.sh. The binary self-test passed locally. The wrapper records elapsed time, peak RSS and exit code in check.log. Actual runtime, memory, the first kernel verdict and receipt ingestion on this new kit remain unverified.

## Reproduction

Regenerate the earlier 001247 collective directory as in ../../README.md. Run emit.py alongside the pinned splice.py from ../../../424222 with the collective directory and a new bounded output directory. Run static.py with the original build root, staged OMA checkout, bounded directory, fresh OMA copy and collective directory. Finally run pack.py with the bounded directory, resulting OMA copy and the 42422442 source package. Compare kit/SHA256SUMS and the two JSON audits.
