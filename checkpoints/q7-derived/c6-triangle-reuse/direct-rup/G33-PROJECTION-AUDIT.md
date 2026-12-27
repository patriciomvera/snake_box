# G33 archived proof projection audit — no new search

Recovered exact historical private inputs, SixFortySources.zip SHA `3fbd84cd689542519b76e2385053b1549445d5d7cace72ad6d50b9421c4d1658`; original G33-inputs.zip SHA `a6e1ce76c64e8a436c55d74f47e8020b5d637f82999d028201ce0ed05e1bf918`. Durable five-group source project SHA `afd6bac87067dd07d5e46fc02a9d60b4cce654c1e8cb9f5f4dbe038fb2b29494`; root32 patch SHA `3db058db3227e13be1ecdd03b47379ba332403d426ba5ba709159138c16e1747`. No private source data or raw CNF/LRAT included in this public checkpoint.

Exact group G33 comprises pairs `(31,34),(31,38),(34,36)` with fixed root `[0,40,48,33]`. Pair `(34,36)` already has an independently checked geometric weighted-incidence theorem `g33pair34_36` (public G33PairStandalone.lean), so only the first two support-pair candidates were specialized against the original archived positive-RUP proof.

Run `python project-g33-archived.py 31 34` and `python project-g33-archived.py 31 38` in a directory containing the original G33-inputs.zip. This deterministic replay fixes the exact physical double-column assignment, propagates archived root implications and replays original ordered positive LRAT hints under the resulting assignment, without any solver call or path enumeration. Each projected retained clause is independently checked by its original ordered RUP hints. The script checks exact raw CNF/LRAT SHA-256 before replay.

| Pair | Fixed/propagated variables | Reachable root clauses | Reachable derived clauses | Reachable ordered hints | Empty clause ID |
|---|---:|---:|---:|---:|---:|
| 31,34 | 178 | 4,458 | 26,373 | 559,982 | 113,556 |
| 31,38 | 178 | 4,339 | 26,915 | 604,869 | 110,721 |

Generated private deterministic records SHA-256: `pair-31-34.json` `14e97a33c85bf052f86ee7f7469d6c2e7ace3eb29855bb3273face2081c8c016`, `pair-31-38.json` `b8db8da74d5c2aa50c60ffe10957243ec31a7cabb631b5a11462971b9ee7372c`.

The shared original G33 direct source project (7.56 MB, 33,610 reachable adds, 826,354 hints) is smaller than the two projected branches combined. Retain that shared route; neither projection is a new Lean proof, official checker verdict, completed root, or original credit. G25/G7/G11 have respectively 3,689,987/13,328,908/12,204,989 reachable hints and no smaller archived source-only replacement was found. All 49 historical six-port supports across G groups have distinct exact signed-coordinate isometry orbits. An ordinary multiplicity-incidence sweep over same-parity port subsets closes only the already-certified G33(34,36) case. Further geometric or certificate work would require substantive new proof-format development; no new runtime launched.
