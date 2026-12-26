# C7.H1.H2: 149 accepted checker receipts

Base: 380ce655d7e755c415bd973c3cccb572d789b1cc. This directory only records receipts that the unchanged checker already accepted. It does not change the checker, the workflows, or checkpoints/q7-terminal.

| Run | Run head | Accepted receipts | Leaves | Reductions |
|---|---|---:|---:|---:|
| 51941207498 | 4c23651790377005a8513156ae0a9a6a8ff12446 | 80 | 80 | 0 |
| 51941929418 | 04599d19060b3364775086289d6e7dc6c4392547 | 69 | 49 | 20 |
| Total | | 149 | 129 | 20 |

- `<run>/<group>/` holds the receipt files exactly as stored in the GitHub Actions artifact (verdict.json, checked.sha256, check.log, lint.log, tests/). Each artifact zip digest matched the digest reported by the GitHub API, and every copied file is byte-identical to the zip entry.
- `../<group>.receipt.json` and `../<group>.verdict.json` follow the existing delivery17 convention. The verdict is the artifact verdict byte for byte. The receipt records the job URL, the run head as revision, the SHA-256 of the source and its ordered inputs as stored in 380ce655, the verdict SHA-256, and the metrics lines from the job log.
- `receipts_149.json` and `receipts_149.tsv` list group, run, job, artifact, target, source SHA-256, verdict and queue status. `receipts_149.sha256` covers every file added by this commit except itself.

Checks, all 149: verdict accepted, ok true, reason "kernel accepted; axioms within propext, Classical.choice, Quot.sound" (the verdict has no separate axioms field), 0 mismatches in checked.sha256, source SHA-256 in tests/lineage.json equal to cases.json at 380ce655 and to the source blob at 380ce655, verdict target equal to the cases.json target, and the cases.json entry unchanged between the run head and 380ce655. No group repeats within the 149, and none of the 149 was among the 41 vseven groups already marked verified in DELIVERY-QUEUE.md at 380ce655.

For the 20 reductions, verdict "problem" and tests/identifier carry a trailing ".R1" that the cases.json target does not. The verdict "target" field matches the cases.json target in all 149.

DELIVERY-QUEUE.md: the vseven_delivery section goes from 41 verified / 587 pending / 209 MISSING CHILD to 190 verified / 438 pending / 209 MISSING CHILD. Exactly these 149 groups changed from pending to verified. A verified group receipt is not subtree credit: only complete subtrees with all child receipts count toward the original ledger.
