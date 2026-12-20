# H₂ checkpoint and external dependencies

The checked local proof is preserved at `ea802d9f79bd99934f2ed61a3b2a936143db233b` on this branch. The additional files here document the inputs and fill in the remaining text sources. The proof and earlier checksum manifests are unchanged.

## Check what Git contains

From the repository root on Python 3.11 or newer, run

    python3 -B checkpoints/h2-local/verify.py

This checks the text manifests and the recorded audit. It runs no Lean process. To check the source mappings against the original private packages as well, supply either or both paths.

    python3 -B checkpoints/h2-local/verify.py \
      --consumer /absolute/Q7-H2-local-final.zip \
      --producer /absolute/Q7-bank-producers.zip

Each TSV has three tab-separated fields in order. They are the SHA-256 digest, the original input path and the repository path. The first two maps cover every top-level ZIP member ending in .lean, .py, .sh, .c or .names. The original higher certificate inputs remain under [src](../../src/) and the [checkpoint manifests](../h2-6687/manifests/). Some generated proof data exists only in the external banks.

* [consumer.tsv](consumer.tsv) maps the application sources and replay scripts. The [checked statement](../h2-6687/r2/high/closure/root/Bound.lean) and [downstream audit](../h2-6687/r2/high/closure/root/AuditBound.lean) use the same local definitions as the recorded check.
* [producer.tsv](producer.tsv) maps the interface producers, adapters, port groups, toolchain pins and import graph. Archive layout matters. Run the producer scripts from a restored kit. The unsplit B, E and F sources and JoinedFive are historical. The completed run uses B1/B2, E1/E2 and F1/F2 and JoinedFiveSplit. Seven uses Y1–Y4.
* [lower.tsv](lower.tsv) maps lower-case replay prerequisites relative to the original integration directory. The earlier aggregate and a crossing-three module share the name LowClosed. Use the [separate adapter procedure](../h2-6687/r2/high/closure/root/replay-root.md). The two C3 checksum files belong one level above that directory.

## What must be kept separately

The [external SHA-256 list](../h2-6687/r2/high/closure/evidence/Q7-H2-SHA256SUMS) identifies the private downloads. Those files are outside Git. The [clean replay transcript](../h2-6687/r2/high/closure/evidence/clean-H2.log) omits two temporary directory lines. The hash of Q7-H2-fresh.log refers to the original log.

| Purpose | Required external inputs | Verification |
|---|---|---|
| Recheck the assembled local bound | Q7-H2-local-final.zip with the compiled theorem interfaces and BoardMath.tar.zst | [Full replay](../h2-6687/r2/high/closure/README.md) and [4,865 Mathlib file pins](consumer/lower/mathlib.sha256) |
| Recheck just the higher minima | Q7-H2-local-final.zip, or the earlier Q7-high-62251969.zip with its own instructions | Run `bash verify.sh --high-only` from the extracted **final** ZIP |
| Reproduce 5–7 interface producers | Q7-bank-producers.zip, matching original higher banks including Higher-base.zip, BoardMath and the pinned toolchain | [Adapter dependencies](producer/reader/deps/README.md), [import graph](producer/reader/imports.tsv), [original input manifest](../h2-6687/manifests/private-inputs.sha256). The kit's private-inputs.sha256 selects paths starting with higher/. EXTERNAL.sha256 also includes BoardMath.tar.zst. |
| Reproduce the lower and parent interfaces | Original C2 cache, C3 proof banks, C4 archives and objects, packet size log, pairing objects, diagnostic modules and matching source checkouts | [Lower inputs](../h2-6687/r2/high/closure/root/inputs.sha256), [C4 pins](../h2-6687/r2/high/closure/root/lower-inputs.sha256), [parent pins](../h2-6687/r2/high/closure/root/parent-objects.sha256) |
| Official checking | Full pinned upstream project, Mathlib and checker-compatible source proofs for the remaining bank-backed obligations | [Upstream pins](../h2-6687/r2/high/UPSTREAM.lock) and [staged lint evidence](../h2-6687/r2/high/evidence/preflight.txt) |

The compact replay trusts previously checked imported objects. A clean extraction verified the applications in stock Lean. It did not recompile the historical proof banks. Neither the compact ZIP nor this branch is an official submission.
