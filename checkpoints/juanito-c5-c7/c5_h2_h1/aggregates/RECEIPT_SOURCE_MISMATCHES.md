# Two published receipts whose source SHA-256 differs from the archived source

Audit 2026-12-29 (CLT). No Lean and no checker were run.

## ib_zh5_H1_leaf_max
- Target: ZH5.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H1
- Receipt metrics sha256 `5128f52effc44ffd2d4dfa15f7802cc53043cda392dacc644ac31e2e2275d13b`, 463114 B, accepted, checker 26b4f6bc.
- Current/archived source (indexed_bank and package zh5_R1_H1_R1_H2_R1_H4): `a687f685b845b5494d6c51a3f344785eb3e558967229c158335dfff529f6add4`, 463466 B.
- Exact source of the receipt (sha 5128f52e): NOT FOUND. Searched local files and archives under /workspace, /tmp, /home/box; all git blobs stored locally in this clone (75,543); remote branch tips and path history (the archived path has a single version, added in 8c2ac5bc together with the receipt).
- Accepted receipt for the current source a687f685: YES, Kai, `202f99d2779bb4f49f1a4fbf8f958513de2fe5d5:checkpoints/q7-zh5-h4-h2-h4-mismatch-whole49/actual-final27/ib_zh5_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1.json` (source_sha256 a687f685, verdict accepted, axioms within the allowed set). Kai's HISTORICAL-MISMATCH-AUDIT.json says the historical receipt is not credited to the current source.
- The historical receipt is not credited.

## ib_zh5_H1_H2_R1_H2_R1_H2_R1_H1
- Target: ZH5.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
- Receipt metrics sha256 `f29417fcfc7cd261ffab17a5e5c54eed5e6140e121da6c5fe4b77798b092066b`, 243789 B, accepted, checker 26b4f6bc.
- Current/archived source (indexed_bank): `de8a67977acf1311b1a009d9dde2fda2cf0c12ba191144ab164027336022f962`, 243949 B.
- Exact source of the receipt (sha f29417fc): NOT FOUND (same search as above).
- Accepted receipt for the current source de8a6797: NONE FOUND. No remote branch holds a receipt file for this tag other than our published one, and the string de8a6797 appears in no remote tree text searched. This node is the only gap in ZH5.R1.H1.
- The historical receipt is not credited.

Because neither receipt's exact source was found, no `sources_by_receipt_sha/` folder was added.
