# Exact C5 triangle closure plan: 35 verified representatives

Base: snake_box 423048a028ea262e93d67fce1b4c3bdaa82b5d79. Official checker 26b4f6bc54ca49aa93a9f51111849daac01d9519. Lean 4.33.1, FC 9097e2f90e66d2f6244209cb1c07f7120d17ec53. No private imports, raw LRAT traces or banks are published.

The complete exact geometric normalization theorem (source/TriangleCoverage5.lean) was verified in Lean with exactly propext, Classical.choice, Quot.sound. It uses checked capacity cuts and exact cube isometries to map every five-crossing path carrying the triangle {0,40,48} to one of 35 explicit archived donor representatives. Thirty belong to the 13 triangle groups; four to shared unconditional root12 donors, one to F61. The shared root12 donors are exactly P127 [0,12,48,7,20], P1221 [0,12,48,21,24], P1231 [0,12,48,31,20] and [0,12,48,31,36]. F61 is the four-port exclusion [0,12,48,61].

Both exact original propositions C5.H1.H1 and C5.H1.H2 now have the same four genuine hypotheses, partitioned 15+15+5 donor representatives plus the checked geometry. Their standalone R2 reduction files are 7,086 bytes, hypothesis lengths 1,072/1,069/860/1,809 characters; geometry proof files ~68 KiB. All pass unchanged pinned lint. Their main theorems passed local Lean using exact H1/H2 expressions from the SHA-verified parent (source/CoverageRootsLocal.lean) with only propext. This local typecheck is not a substitute for official checker guard and verdict.

RUP proof engine (source/RupReplayCore.lean) and physical triangle model (source/TriangleModel5.lean) each passed independent kernel axiom audit with permitted axioms only. The physical model includes exact archived orientation and triangle-loss clauses. Direct compact RUP replay is designed to avoid binary expansion of large recovered certificates.

Official first R1 checker stopped at the documented 1,200-second ancestor-build timeout; no theorem verdict was reached. No subsequent cold checker attempt was launched. RUN-CHECKER.sh stages exact pinned ancestry and only these four source candidates for unchanged official checker verification on an already warm FC installation. It fails closed and does not repeat failures.

**Neither original is counted as closed.** The exact donor proofs remain required. The geometric reduction and pure RUP checker are complete theorems, not new ledger credits. No submission or workflow dispatch was made.
