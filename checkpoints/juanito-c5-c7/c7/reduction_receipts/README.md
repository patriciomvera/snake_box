# C7 Parent Reduction Receipts & Tree Closure Status

- Source PKG commit: `e79ea292835bcf53577e29694057375f16e90225`
- Official checker commit: `26b4f6bc54ca49aa93a9f51111849daac01d9519`

## C7.H1.H2 Summary
- Target: `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2`
- Leaves (proofs): **1399 / 2790** accepted (1095 Juanito Store4 + 304 pre-existing R149/sweep); **1391** remaining.
- Internal reductions: **526 / 933** accepted (all verified against exact PKG SHA-256 and checker `26b4f6bc` are included in this directory); **407** remaining.
- Leaf-closed internal reductions still needing official checker verdicts: **0**.
- Subtrees closed as full chains (root to leaves): **54**.
- Note on `vseven_delivery21433121`: Published as a direct leaf proof in c7/vseven_delivery21433121, whereas in PKG commit e79ea292 cases.json it is split as a 4-way reduction with 4 child leaves; NOT counted as an accepted reduction here.

## C7.H2.H2 Summary
- Target: `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.H2`
- Parent `C7.H2`: accepted (q7-twenty-ledger/evidence/c7_eights/verdict.json)
- Sibling `C7.H2.H1`: accepted (q7-twenty-ledger/evidence/c7_eights_no_fork/verdict.json)
- Public cases in PKG `e79ea292`: **0**
- Status: OPEN - no public proofs or reductions exist in q7-terminal/cases.json (e79ea292); per BRANCH26.md, C7.H2.H2 still needs its own public profile bridge without replaying private bank groups.

## Candidate Subtree Closure Table
| Subtree | Leaves Accepted | Internal Reductions Accepted | Chain Closed? | Missing Reductions |
|---|---:|---:|---|---:|
| `vseven_delivery1` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery21422` | 10/10 | 3/3 | **YES (100%)** | 0 |
| `vseven_delivery21431` | 10/10 | 3/3 | **YES (100%)** | 0 |
| `vseven_delivery21432` | 40/40 | 13/13 | **YES (100%)** | 0 |
| `vseven_delivery214112` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery214342` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery214344` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery214122` | 13/13 | 4/4 | **YES (100%)** | 0 |
| `vseven_delivery214232` | 10/10 | 3/3 | **YES (100%)** | 0 |
| `vseven_delivery2141113` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery214111` | 10/10 | 3/3 | **YES (100%)** | 0 |
| `vseven_delivery214133` | 10/10 | 3/3 | **YES (100%)** | 0 |
| `vseven_delivery214144` | 10/10 | 3/3 | **YES (100%)** | 0 |
| `vseven_delivery214213` | 19/19 | 6/6 | **YES (100%)** | 0 |
| `vseven_delivery214211` | 34/34 | 11/11 | **YES (100%)** | 0 |
| `vseven_delivery21421` | 55/55 | 18/18 | **YES (100%)** | 0 |
| `vseven_delivery214134` | 16/16 | 5/5 | **YES (100%)** | 0 |
| `vseven_delivery214121` | 28/28 | 9/9 | **YES (100%)** | 0 |
| `vseven_delivery21442` | 37/37 | 12/12 | **YES (100%)** | 0 |
| `vseven_delivery214334` | 28/28 | 9/9 | **YES (100%)** | 0 |
| `vseven_delivery214142` | 28/28 | 9/9 | **YES (100%)** | 0 |
| `vseven_delivery214114` | 34/34 | 11/11 | **YES (100%)** | 0 |
| `vseven_delivery214124` | 46/46 | 15/15 | **YES (100%)** | 0 |
| `vseven_delivery214343` | 52/52 | 17/17 | **YES (100%)** | 0 |
| `vseven_delivery214113` | 52/52 | 17/17 | **YES (100%)** | 0 |
| `vseven_delivery214123` | 67/67 | 22/22 | **YES (100%)** | 0 |
| `vseven_delivery214332` | 61/61 | 20/20 | **YES (100%)** | 0 |
| `vseven_delivery214333` | 73/73 | 24/24 | **YES (100%)** | 0 |
| `vseven_delivery214412` | 67/67 | 22/22 | **YES (100%)** | 0 |
| `vseven_delivery214411` | 79/79 | 26/26 | **YES (100%)** | 0 |
| `vseven_delivery214331` | 121/121 | 40/40 | **YES (100%)** | 0 |
| `vseven_delivery214233` | 115/115 | 38/38 | **YES (100%)** | 0 |
| `vseven_delivery214341` | 163/163 | 54/54 | **YES (100%)** | 0 |
| `vseven_delivery21434` | 223/223 | 74/74 | **YES (100%)** | 0 |
| `vseven_delivery21433` | 283/283 | 94/94 | **YES (100%)** | 0 |
| `vseven_delivery2143` | 556/556 | 185/185 | **YES (100%)** | 0 |
| `vseven_delivery21411` | 100/100 | 33/33 | **YES (100%)** | 0 |
| `vseven_delivery21412` | 154/154 | 51/51 | **YES (100%)** | 0 |
| `vseven_delivery2141221` | 10/10 | 3/3 | **YES (100%)** | 0 |
| `vseven_delivery21412212` | 7/7 | 2/2 | **YES (100%)** | 0 |
| `vseven_delivery214122122` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery2141332` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery2141333` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery2141442` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery2141443` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery2142132` | 10/10 | 3/3 | **YES (100%)** | 0 |
| `vseven_delivery21421323` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery21421324` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery214221` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery2142321` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery2142322` | 4/4 | 1/1 | **YES (100%)** | 0 |
| `vseven_delivery214231` | 16/325 | 13/108 | **YES (compact214)** | 0 |
| `vseven_delivery21423` | 142/451 | 55/150 | **YES (compact214)** | 0 |
| `vseven_delivery2142` | 208/517 | 77/172 | **YES (compact214)** | 0 |
