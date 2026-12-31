# C6.H2.H2 transfer — open

The [reduction](reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.lean) has two children. The first repeats the exact proposition of C6.H2.H1 in the common parent. The [second child](proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.lean) proves the geometric transport for a six-crossing fork without assuming a fourth port from either list. It preserves the side sequence and exhibits a valid path with fourth port 7 or 21. The reduction applies the first child to that path. Both local checker verdicts are accepted. **The first child is open.**

The exact residual is `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1`. The body comparison in prepare.py uses the original parent directly. Even a definitionally identical proposition under another ID needs its own evidence. The #30 recursive archive at f203ee122a29253ae9be71f0b7c191a58537f60d does not put a theorem of that type in the environment. In particular its reduction main still takes three arguments.

## Reproduce the evidence without replay

From this folder at this commit run

```sh
python3 -I verify.py transport-53013075592.json route-53014773094.json
python3 -I profile.py
```

The first command compares archived checker verdicts, checksums, lineage, guard, axioms, source digests and both lint results. The second reads the original sealed graphs. See TRANSFER.json for exact pins, run IDs, measurements and the import control. Both raw bundles contain evidence/ files in base64 tar.gz form. Inspect the two pinned input files in the ancestor package at checkpoints/q7-derived/c6-independent-donor-roots/R21-eighth224-two-depth4-ready/ revision c2e8b7660054e8ebea23abfd29e2a1b0903c046a. The standalone geometry adapts ForkEvidence.lean and Redirect.lean at 70f6e7d605e6d880c283b476b62c27b1cebb8607.

The original entry point was `bash tools/oma.sh check <id>` at 26b4f6bc54ca49aa93a9f51111849daac01d9519. See .github/workflows/c6-transfer-proposed.yml and c6-transfer-route.yml at repository root. The first job accepted the reduction and then stopped before the next check because the dedicated FC checkout had been used. The second job checked only the route in a fresh environment. To reproduce either independently, select only its GROUP in a fresh checkout. The measured client times include preparation inside check-leaves.sh, excluding cache warmup.

## Remaining constraints

Current lint snapshot 5d9c19aabfcc295f24b9f12c8b9c6f692b13648e requires the parent import followed only by Mathlib imports. Control 53016211699 inserted only the sibling import into the accepted geometry proof and got exactly one error. Local staging supplies 89fa plus two proposed parents. The historical 89fa reduction is absent at this snapshot. These checks do not confer a public ID or a merge. The current rules in lib/join.ts require parent merges before filing steps.

The narrow reuse request would be a maintainer-supported dependency mapping from the exact residual to the fully certified #30 theorem, with kernel type checking after certified assembly. This mechanism has not been granted. Without it, an independent proof or retargeted tree needs fresh checks under the new ancestry. Direct copying would affect 2,928 recorded nodes plus both excluded p000–031 prefix subtrees. Historical timing for just 787 recorded checks totaled 150.612 hours of summed elapsed time. This is neither a lower bound for other proofs nor a forecast. No copy, upstream submission or maintainer contact was made.
