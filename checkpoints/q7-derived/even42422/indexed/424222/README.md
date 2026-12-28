# C4.H2.H1 — 424222 source plan

**No dispatch or new kernel verdict.** The exact 42422 parent reduction is already registered. Its four child scopes total 46,054 nodes plus that parent. 424221 has 1,665 existing records (including successful job evidence), 424223 has a 260-node recursive seal at 8db31105da23c5324319de462899304006e3251f. 424224 has 112 recorded and 43,771 remaining under 4242244, outside this selection. The source graph, evidence tiers and seal are separately pinned by plan.json. No original claim is credited here.

For 424222, audit.py checks all 28 existing source chains and raw registered receipts including guard and axioms. The 17 uncovered roots require exactly 218 new checks, comprising 141 proofs and 77 genuine reductions. There is no further join to rerun. The ordered sources are regenerated from public files at 5ebcbcf387547f64d9e92dc2ada2778443b5b7b8. The first 2 ancestor hashes bind the proposed outer parents. Each next digest hashes the concatenation of the previous binary digest and the next binary SHA-256. Both original and generated chains are pinned.

| Selection | Branch below 424222 | Checks | Dependency |
|---|---|---:|---|
| g1 | 111 | 14 | First five complete 1111 if accepted. All 14 complete 111 with its 25 receipts |
| g2 | 112 | 20 | Independent |
| g3 | 113, 114 | 18 | Independent |
| g4 | 12 | 24 | Independent |
| g5 | 13 | 20 | Independent |
| g6 | 14 | 12 | Independent |
| g7a, g7b | 2 | 23 + 23 | Gate g7b on accepted g7a |
| g8a, g8b | 3 | 25 + 25 | Gate g8b on accepted g8a |
| g9 | 4 | 14 | Independent |

The groups are scheduling units. Enforce plan.requires and all postorder dependencies before running, and exclude any newly accepted or active work. Start with g1 for a complete nested parent. The selector prepares sources only. It neither submits nor calls Actions.

## Reproduce

Use Python 3 with assertions enabled. Set REPO to a Git checkout with both immutable revisions above available and BASE to a working tree at the public packages revision 5ebcbcf. From this directory run

```sh
python3 audit.py "$REPO"
P="$BASE/checkpoints/q7-even-42422-membership"
E="$BASE/checkpoints/q7-even-emergency"
python3 select_scope.py g1 "$P" "$E" /tmp/c4-fresh-g1
# Optional full dry reproduction, without Lean
python3 dry.py "$P" "$E"
```

Use a nonexistent destination. Stage only cases.json entries in order.json and their inputs. Numeric auxiliary directories contain generation intermediates. Compare cases.json, order.json and nodes.json against dry.json before any checker run. The dry test rebuilt all groups independently and verified the materialized ordered inputs and targets. A fresh overlap check is still required before dispatch.

Ten unaccepted common reductions carry indexed theorem bodies using the same physical signature. No registered ancestor changes. The splice transformation fits 100 of 106 large Store4 proofs. The six remaining indexed proofs (42422212113, 424222131111, 4242221311131, 4242221311132, 4242221312, 42422221113) retain unsplit replay because splitting exceeded the byte limit. Their runtime is unmeasured. The largest selected file is 524,186 bytes. The full set uses 59,196,734 source bytes excluding proposed ancestors.

lint.json records the unchanged 26b4f6bc54ca49aa93a9f51111849daac01d9519 tools/lint.py results on the staged sources and ordered inputs with OMA_LINT_BASE at that pin, using data/catalog.json. This static audit does not stand in for merged ancestry compilation, the official statement guard, kernel check or axiom audit.

Plan SHA-256 `e637d16674281736665cfc096444da5ffc14620c57afdd7275a0eb3d04d39665`. Static lint SHA-256 `88e17ffb20cead07d68d5842a289fc7e52beccd1999074168eac7ae590a1f417`. Dry selector SHA-256 `92fa2d9fb09be09bab5b70fcf5cd9bd1b7cba7321b6ac395ae188b2eb08b5ec7`.
