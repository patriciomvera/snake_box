# Exact C5/C6 source-delivery closure audit (2026-12-27 03:54:18Z)
Fixed original ledger remains **28/40**. No new original credit.

Source baseline 423048a028ea262e93d67fce1b4c3bdaa82b5d79; local
cases.json Git blob d77f54f7b693b4190d0fabea11f4e65b8f0db8ec exactly
matches the public file. Receipt and dependency provenance are in
closure-audit.json.

## C5.H2.H2 (square5_delivery0)
Root and child1 geometry accepted; outstanding pure five-port exclusions
[0,12,48,60,21] and [0,12,48,60,31] with full exact five-crossing profile.
74 durable exact source-SHA-matched receipt and verdict pairs.
Run 51948443802 at ec46f2cac6d9d2607346d5dd531f1871a5b68f58:
195 registered jobs, 135 successful, 20 running, 40 queued as of snapshot.
All 195 candidate and ancestor Git blobs match the current source tree;
same check-leaves.sh, validate.py, pinned OMA objects, parents tree.
A successful official checker step requires candidate SHA verification,
accepted kernel verdict, exact statement guard, linter equivalence and
permitted-axiom audit. Five sample real job logs confirmed PUBLIC_VERDICT
and explicit acceptance. No duplicates with the 74 durable receipts.
209 unique checked nodes; subtrees 241 and 242 complete; no full original.
611 existing proof leaves and 199 reductions remain unchecked; 13 child
sources absent from current registered tree. y21 542 leaves/172 reductions,
y31 69/27 plus 13 absent source nodes.
Juanito branch 0b6058e93d6a9139dc977812251028c56f18e9d7 has public exact
2,257-file (1,122 reductions/1,135 leaves) replacement source manifest for
the 13 missing y31 nodes. SHA
b5b34c0d8315eb0802e0cc1dd12e3d01ebe8f8b27f9e41d85f61820bfad95af9.
Private archive 56,517,060 bytes SHA
b676a45e12423a5dae7b80bb237da5b8c1029bfe7bd7110f18ddf7bcd798314f,
not present in currently accessible Library. The 13 private fresh compact
CNF/LRAT and DAG inputs are likewise absent; public solve_sq3_compact.py
calls CDCL to regenerate, emitter requires these inputs.
Do not rerun search or duplicate Juanito. Existing square5 route to
C5.H2.H2 does not need C5.H2.H1's separate four-premise tree.

## C6.H2.H1 (pair6_delivery0)
Root + child1 geometry accepted. Two pure donor exclusions
[0,12,48,7] and [0,12,48,21], full exact six crossings.
28 unique Codespace receipts from b99b58ad matched by exact target,
candidate SHA, subgoal arity, accepted verdict, statement guard; 19 overlap
published receipts already in 9a16d245/423048a, not counted again.
30 accepted nodes including root/1. 41 source frontier missing,
35 existing unchecked proof leaves, 50 unchecked reductions.
Six shallow missing propositions 21/22 (R7, 14/21 clauses) and 31/32/33/34
(R21, 9/12/25/40). Existing parents 2,3,23,24 only declare H and main;
all replay steps within main use those explicit hypotheses, not
unconditional helper declarations. Direct reachable RUP closure measured
separately shows almost entire refutation necessary for even one group.
Exact reuse6 is an implication, not independent resolution of H2.

## Other six originals
C5.H2.H1 alternate four-premise roots 22934e67/0b6058e9:
F61/ZH5 7,792 private generated files; square5 unresolved; H4 15 residual
pairs (6 slack1 emitted, 9 slack3 RUP-validated, not final Lean acceptance).
reuse5 implication does not authorize sibling imports.
C5.H1.H1/H2 exact triangle transfer/coverage at 8012c40e: still need
unconditional triangle groups, shared root12, F61 donor exclusions.
C6.H1.H1/H2 exact triangle transfer at 5a58e163: still need five G-group
and R7/R21 donors. C6.H2.H2 shares the exact two donor exclusions.
No complete original among the eight.

## Priority
C6.H2.H1 has fewer registered unresolved nodes but missing shallow
sources cover entire heavy R7/R21 refutations. C5.H2.H2 has an emitted
source path to all registered missing y31 frontier nodes, and existing
Actions are progressing; prioritize recovering the already produced
private archive and completing y31/244 only, without starting duplicate
queues. If archive remains inaccessible, do not claim a deliverable
or rerun CDCL. Exact direct RUP C6 bridge and cost audit provide alternative
controlled modular proof plan, not current-format acceptance.
