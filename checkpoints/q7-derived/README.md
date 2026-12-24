# Q7 derived obligations

Base [96f3984](https://github.com/patriciomvera/snake_box/commit/96f3984c6f29315d685b85b17b41e3e50313b993) · [prior verdicts](../q7-twenty-ledger/ACTIONS.md) · [exact declarations and source hashes](obligations.json)

**[Fixed ledger](FIXED.md) · 23/40 complete.** There are 17 outstanding public IDs. Direct parent receipts replace their descendants without adding any credit.

The previous run already discharged C7.H1.H1 and C7.H2.H1. Each is the missing-fork case under its own profile. Both all-forks cases remain separate. Counts track checks against pinned proposed parents. Upstream submission and merge are separate steps.

The [C2.H1.H1 source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H1.lean) passed [the official client](https://github.com/patriciomvera/snake_box/actions/runs/51082629789/job/157731521333) with zero new hypotheses. The proof uses the imported five-dimensional bound. With at most one flip the only possible split has two 13-edge runs. Their projected odd vertices away from the junction, together with its five neighbors, would require 17 places in a color class of size 16. See the [audit](accepted/C2.H1.H1/check.log) and [runner instructions](../q7-terminal/README.md).

## New terminal proofs since 02ab00b451

Each file listed here was checked as a complete public proof with the exact staged ancestors. All certificates are inline and every result has zero additional hypotheses. The source code and the unmodified verifier JSON are linked separately.

| ID | Proof | Check | Audit |
|---|---|---|---|
| C2.H1.H2 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H2.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51091776717/job/157763421336) | [Log](accepted/C2.H1.H2/check.log) |
| C2.H1.H3 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H3.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51093739182/job/157770276472) | [Log](accepted/C2.H1.H3/check.log) |
| C2.H1.H4 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.H4.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51097501316/job/157783468561) | [Log](accepted/C2.H1.H4/check.log) |
| C2.H2.H1 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H1.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51115129239/job/157845548484) | [Log](accepted/C2.H2.H1/check.log) |
| C2.H2.H2 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.H2.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51135024839/job/157915510532) | [Log](accepted/C2.H2.H2/check.log) |
| C3.H1.H1 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1.R1.H1.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51115129239/job/157845547957) | [Log](accepted/C3.H1.H1/check.log) |
| C3.H2.H1 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51115129239/job/157845548680) | [Log](accepted/C3.H2.H1/check.log) |
| C3.H3.H1 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H3.R1.H1.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51115129239/job/157845548629) | [Log](accepted/C3.H3.H1/check.log) |
| C3.H3.H2 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H3.R1.H2.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51135024839/job/157915511012) | [Log](accepted/C3.H3.H2/check.log) |
| PAIR.H1.H1 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H1.R1.H1.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51098727686/job/157787830360) | [Log](accepted/PAIR.H1.H1/check.log) |
| PAIR.H1.H2 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H1.R1.H2.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51098727686/job/157787830355) | [Log](accepted/PAIR.H1.H2/check.log) |
| PAIR.H2.H1 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H2.R1.H1.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51098727686/job/157787830613) | [Log](accepted/PAIR.H2.H1/check.log) |
| PAIR.H2.H2 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H2.R1.H2.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51098727686/job/157787830682) | [Log](accepted/PAIR.H2.H2/check.log) |
| PAIR.H3.H1 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H3.R1.H1.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51098727686/job/157787829496) | [Log](accepted/PAIR.H3.H1/check.log) |
| PAIR.H3.H2 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H3.R1.H2.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51098727686/job/157787830505) | [Log](accepted/PAIR.H3.H2/check.log) |
| PAIR.H4.H1 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H4.R1.H1.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51098727686/job/157787830532) | [Log](accepted/PAIR.H4.H1/check.log) |
| PAIR.H4.H2 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H4.R1.H2.lean) | [Official client](https://github.com/patriciomvera/snake_box/actions/runs/51098727686/job/157787830402) | [Log](accepted/PAIR.H4.H2/check.log) |

These proofs project a hypothetical path onto five coordinates. Double columns have at most two occupied neighbors. At two flips the [incidence bounds](two-axis/README.md) force three holes at each of two nonadjacent ports of opposite color. Checked permutations leave 14 geometries. For each one, an integer combination of degree equations would require an impossible sum of endpoint weights.

At three flips the two projected endpoints contribute with opposite signs. Lean normalizes the ports to three sets, maps all 466 compatible hole lists into 86 classes, and excludes each. A remaining disconnected degree assignment contradicts the required edge along a coordinate in the projected path.

At four flips the path endpoints differ on exactly three axes. Lean maps the eight possible port sets and their compatible hole lists to 156 classes. The proof uses signed degree identities, endpoint restrictions and connectivity. C2.H1 now has all four complete child proofs. No other C2 parent is counted on that basis.

The PAIR files prove the same stronger lemma. Two mutually separated induced paths with 27 total edges cannot exist in the six-dimensional cube. The proof derives six port charts and uses checked cube isometries to route the hole sets to 46 signed degree certificates. The files share the argument and each invokes it on its own exact public statement. Only the individual accepted verdicts above count.

The [shared 26-edge proof](geometry26/README.md) passed for C2.H2.H1, C3.H1.H1, C3.H2.H1 and C3.H3.H1. All four receipts count as one distinct proposition. A projection with a least-used axis gives 15 double sets. The proof verifies the isometries, covers 332 occupancy classes and excludes each using degrees, endpoints and component cuts. The archived component tags are [reconciled here](geometry26/reuse.py).

The two singleton certificates use a common projection, including 3+5 hole distributions. Within 618 geometry classes, two possible heavy masks map to the same donor. The C2 light side has two fixed tips. C3 allows one residual degree deficit. The certificates determine vertex occupancy without enumerating path order. Acceptance is recorded individually in the table above.

## Direct parent proofs

These alternatives prove the parents outright. The corresponding children already have their own receipts and are counted only once. After the relevant ancestors merge, use the direct proof instead of the intermediate reductions and their descendants. These are checks against the exact staged parents from [PR 335136](https://github.com/lefttosolve2/open-math-agents/pull/335136), not submissions.

| Target | Complete source | Official client | Audit | Replaces |
|---|---|---|---|---|
| Separated pair bound | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.lean) | [Verdict](direct/pairroot/verdict.json) | [Job](https://github.com/patriciomvera/snake_box/actions/runs/51101429948/job/157797334057) | 5 reductions and 8 leaves |
| C2.H1 | [Lean source](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.lean) | [Verdict](direct/c2_all/verdict.json) | [Job](https://github.com/patriciomvera/snake_box/actions/runs/51101429948/job/157797333662) | 1 reduction and 4 leaves |

## Reconciliation

Lean compared every pair of closed propositions under full transparency. The [903 comparisons](comparison.log) found six matching pairs, all among the four instances of the same separated-pair bound with total length 26 and shorter length 1 through 12. The representative is C2.H2.H1. The three [kernel-checked equalities](Matches.lean) use only propext. Each ID still needs an eligible proof against its own parent. No semantic identification beyond definitional equality is assumed.

For C2.H1.H4 the earlier hypothesis string also included the following private theorem. In the four PAIR H2 records it included the following set_option command. The exact declaration bodies come from the source files, and both the raw and corrected hashes are retained. No accepted parent source was changed.

Run `bash check.sh` here on Linux with Lean 4.33.1. It checks the saved results, reconstructs each expression, and checks the extracted definitions and equalities. It performs no path search. The equality checks establish statement identity only. Each new terminal verdict, if present, is recorded under accepted.

## Source results outside the official proof count

The [25-edge middle-run cuts](quota25/README.md) check conditional color and degree bounds. C2.H3.H1 remains pending.

The [C3.H2.H2 source](zero25/README.md) checks the full statement locally assuming the Q5 bound. The single file exceeds 512 KiB. The fixed ledger requires an official acceptance.

The [single middle-run proof](middle26/README.md) checks C2.H3.H2 locally assuming the five-dimensional bound. The standalone candidate supplies hi5 and is above the default size limit.

The [13+13 classifier](halves/README.md) maps every heavy support to 15 donors. [C2.H2.H3](halves/C2/README.md) has a complete local modular proof. Its single-file export exceeds the standard size cap. [C3.H3.H3](halves/C3/README.md) also has a complete local modular proof above the export limit. Neither is included in the official count.

The [C5/C6 fork lemmas](fork/README.md) exclude fourth ports 3, 15, 23, 29, 63 under the respective triangle-free hypotheses. Port 60 admits a checked normalization. The residual ports are 60 for C5.H2.H2 and 31, 60, 61 for C6.H2.H2. The [checked implications](fork/Redirect.lean) transfer C5.H2.H1 to C5.H2.H2 and C6.H2.H1 to C6.H2.H2. This saves two independent proofs once the antecedents close. Each target still requires a source file. No public subgoal was added.

The [26-edge pair conditions](pair26/README.md) reuse the shared 27-edge proof. Every endpoint is blocked, and a minimum of four flips admits a projection with four holes of each color. These earlier necessary conditions are superseded by the complete geometric proof above.

## Remaining source proofs

All 17 pending IDs have earlier local applications of private interfaces. Those imports cannot stand in for source-only proofs. A successful direct parent above does not change these totals.

| Work | Distinct | IDs | First missing public proof |
|---|---:|---:|---|
| Other C2 | 4 | 4 | See the pending C2 expressions in [the fixed ledger](FIXED.md). |
| Other C3 | 7 | 7 | See the pending C3 expressions in [the fixed ledger](FIXED.md). |
| C4.H2 | 2 | 2 | Exclude the complement of the three checked tuples for even and odd budgets. |
| C5 and C6 | 8 | 8 | Close both triangle lists and the first fork list per crossing. The checked transfers then handle the second fork list once the complete donor proof is inlined. |
| C7 | 2 | 2 | Supply the shared port certificates for both all-forks profiles. The missing-fork proofs are separate. |

The [public ledger](#ledger) links each ID to its exact statement. The original private bank proofs and logs are outside this repository. No new public reduction is required for any result reported here.

## Ledger

| Target | Work representative | Official checker |
|---|---|---|
| [C2.H1.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.lean#L10) | C2.H1.H1 | [Proof accepted](accepted/C2.H1.H1/verdict.json) |
| [C2.H1.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.lean#L23) | C2.H1.H2 | [Proof accepted](accepted/C2.H1.H2/verdict.json) |
| [C2.H1.H3](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.lean#L36) | C2.H1.H3 | [Proof accepted](accepted/C2.H1.H3/verdict.json) |
| [C2.H1.H4](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.R1.lean#L49) | C2.H1.H4 | [Proof accepted](accepted/C2.H1.H4/verdict.json) |
| [C2.H2.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.lean#L10) | C2.H2.H1 | [Proof accepted](accepted/C2.H2.H1/verdict.json) |
| [C2.H2.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.lean#L21) | C2.H2.H2 | [Proof accepted](accepted/C2.H2.H2/verdict.json) |
| [C2.H2.H3](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.lean#L38) | C2.H2.H3 | Open |
| [C2.H2.H4](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H2.R1.lean#L55) | C2.H2.H4 | [Accepted reduction and four complete proofs](center-split/) |
| [C2.H3.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.lean#L10) | C2.H3.H1 | Open |
| [C2.H3.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H1.R1.H3.R1.lean#L27) | C2.H3.H2 | Open |
| [C3.H1.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1.R1.lean#L11) | C2.H2.H1 | [Proof accepted](accepted/C3.H1.H1/verdict.json) |
| [C3.H1.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1.R1.lean#L22) | C3.H1.H2 | [Accepted bridge and four complete proofs](blocks24/) |
| [C3.H1.H3](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1.R1.lean#L54) | C3.H1.H3 | [Accepted bridge and four complete proofs](blocks24/) |
| [C3.H1.H4](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H1.R1.lean#L86) | C3.H1.H4 | [Accepted two-stage assembly](blocks24/SPLIT4.md) |
| [C3.H2.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean#L11) | C2.H2.H1 | [Proof accepted](accepted/C3.H2.H1/verdict.json) |
| [C3.H2.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean#L22) | C3.H2.H2 | Open |
| [C3.H2.H3](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean#L42) | C3.H2.H3 | [Proof accepted](accepted/C3.H2.H3/verdict.json) |
| [C3.H2.H4](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.lean#L62) | C3.H2.H4 | [Proof accepted](accepted/C3.H2.H4/verdict.json) |
| [C3.H3.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H3.R1.lean#L10) | C2.H2.H1 | [Proof accepted](accepted/C3.H3.H1/verdict.json) |
| [C3.H3.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H3.R1.lean#L21) | C3.H3.H2 | [Proof accepted](accepted/C3.H3.H2/verdict.json) |
| [C3.H3.H3](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H3.R1.lean#L33) | C3.H3.H3 | Open |
| [C4.H2.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean#L11) | C4.H2.H1 | Open |
| [C4.H2.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.lean#L29) | C4.H2.H2 | Open |
| [PAIR.H1.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H1.R1.lean#L10) | PAIR.H1.H1 | [Proof accepted](accepted/PAIR.H1.H1/verdict.json) |
| [PAIR.H1.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H1.R1.lean#L24) | PAIR.H1.H2 | [Proof accepted](accepted/PAIR.H1.H2/verdict.json) |
| [PAIR.H2.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H2.R1.lean#L10) | PAIR.H2.H1 | [Proof accepted](accepted/PAIR.H2.H1/verdict.json) |
| [PAIR.H2.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H2.R1.lean#L24) | PAIR.H2.H2 | [Proof accepted](accepted/PAIR.H2.H2/verdict.json) |
| [PAIR.H3.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H3.R1.lean#L10) | PAIR.H3.H1 | [Proof accepted](accepted/PAIR.H3.H1/verdict.json) |
| [PAIR.H3.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H3.R1.lean#L24) | PAIR.H3.H2 | [Proof accepted](accepted/PAIR.H3.H2/verdict.json) |
| [PAIR.H4.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H4.R1.lean#L10) | PAIR.H4.H1 | [Proof accepted](accepted/PAIR.H4.H1/verdict.json) |
| [PAIR.H4.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H4.R1.H4.R1.lean#L24) | PAIR.H4.H2 | [Proof accepted](accepted/PAIR.H4.H2/verdict.json) |
| [C5.H1.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.lean#L12) | C5.H1.H1 | Open |
| [C5.H1.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H1.R1.lean#L25) | C5.H1.H2 | Open |
| [C5.H2.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean#L12) | C5.H2.H1 | Open |
| [C5.H2.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.lean#L30) | C5.H2.H2 | Open |
| [C6.H1.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.lean#L12) | C6.H1.H1 | Open |
| [C6.H1.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.lean#L25) | C6.H1.H2 | Open |
| [C6.H2.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean#L12) | C6.H2.H1 | Open |
| [C6.H2.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.lean#L30) | C6.H2.H2 | Open |
| [C7.H1.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean#L9) | C7.H1.H1 | [Proof accepted](../q7-twenty-ledger/evidence/c7_nine_no_fork/verdict.json) |
| [C7.H1.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.lean#L26) | C7.H1.H2 | Open |
| [C7.H2.H1](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.lean#L9) | C7.H2.H1 | [Proof accepted](../q7-twenty-ledger/evidence/c7_eights_no_fork/verdict.json) |
| [C7.H2.H2](../q7-twenty/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H2.R1.lean#L26) | C7.H2.H2 | Open |

## C3.H2.H4 acceptance

[Official job](https://github.com/patriciomvera/snake_box/actions/runs/51361844460/job/158683889577) accepted the [complete proof](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H4.lean). The guard passed. The audit lists only propext, Classical.choice and Quot.sound. Lean took 1569.77 s and the client took 1716.14 s. An earlier fetch of tools/check.sh received HTTP 429 before compilation. The successful job verified pinned blobs and SHA-256 with unchanged checker inputs.

## C3.H2.H3 acceptance

[Official job](https://github.com/patriciomvera/snake_box/actions/runs/51387935639/job/158774618601) accepted the [complete proof](../q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H3.lean). The guard passed. The audit lists only propext, Classical.choice and Quot.sound. Lean took 1587.75 s and the client took 1689.27 s. The [serial profile](timedC3/README.md) took 2900.83 s. [Sharing 33 roots](https://github.com/patriciomvera/snake_box/actions/runs/51372716115/job/158721528940) lowered it to 1989.28 s. [Early pool checks with runner thread settings](https://github.com/patriciomvera/snake_box/actions/runs/51381445308/job/158751971297) passed in 1544.47 s with C3Low.low_outside using only the same three axioms. These are diagnostic timings, with different concurrency in the last measurement. Reproduce the exact accepted source from checkpoints/q7-terminal at ed156f6 by piping git show bfa4e8b:checkpoints/q7-terminal/proofs/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1.H3.lean through python3 share3.py /dev/stdin and then python3 early.py. Verify against candidates.sha256.
