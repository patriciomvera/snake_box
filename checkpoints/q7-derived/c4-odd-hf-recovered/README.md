# C4 odd exact HF receipt recovery and recursive closure audit

- 4212: all 205/205 exact source nodes covered, 204 prior actual successful official-client steps and one new complete raw accepted HF gate.
- 42113: all 93/93 exact source nodes covered, 92 prior actual successful official-client steps and one new complete raw accepted HF gate.
- 42221: exact 72 assigned source nodes ran across four strict pinned workers, all provider stage COMPLETED and all runner commands full-shard; 57 complete raw accepted receipts, 3 partial raw accepted markers, 12 earlier exact nodes have only strict runner-success status because provider tail truncation removed raw evidence. Do not describe these 15 as recovered complete raw receipts. Preserve partial captures independently; no fabricated verdicts or repeated checks.

All complete raw receipt bytes decoded and SHA256 verified against captured hash lines and internal checked.sha256, exact accepted verdict, guard, permitted axioms, exact target, ordered ancestors and source-lineage identity. All 74 source+ordered recursive chain digests (72+2) match pinned submission index. Prior 298 case rows and305 distinct Git blob paths independently reconciled as described in closure audit. Exact raw files are base64-encoded losslessly in each receipt JSON. No new Lean runs or upstream submissions made.

See receipt-audit.json, 42221-provider-status-audit.json, 4212-42113-recursive-closure.json, and prior-*-exact-jobs.json. Original C4.H2.H2 remains subject to other required source/receipt frontiers; do not count an original proposition merely from these two subtree closures.
