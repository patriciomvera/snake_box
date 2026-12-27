# Shared C6 triangle proof model

This is a source-level checkpoint, **not an official acceptance of either original triangle proposition**. SixRootModel and the typed SeedRules validity theorem were checked in Lean 4.33.1. The model recovers the historical mathematical root rules with source-only imports of ForkEvidence and Lean. Store4Core is from the accepted public C7 replay; SeedRules gives independently checked typed validity for its roots and explicit branch bindings. root_rules.py compares the signed literal sets of every archived CNF row to the rule generated in that exact position: all 229,902 rows across G7/G9/G11/G25/G33 matched. The five original private input banks are identified by hashes, but are not published here. The source scripts use the existing authorized archives under private/source and private/G*.

Replay from this directory with the pinned stock Lean 4.33.1:
```
export LEAN_PATH="$PWD"
lean -o ForkEvidence.olean ForkEvidence.lean
lean -o SixRootModel.olean SixRootModel.lean
lean -o Store4Core.olean Store4Core.lean
lean -o SeedRules.olean SeedRules.lean
```
The module-level checked proof logs are provided. Complete original closure still requires all exact support exclusions, R7/R21 transfers, assembly, and unchanged official statement/axiom checker verdict. No new combinatorial search was used.
