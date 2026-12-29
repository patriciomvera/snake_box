# C4.H2.H1 — public source route, no dispatch

The original proposition is node 0. At source revision f9a7c8eb3b70ddf8307c4ad54dbd7913ab89fad8 its complete baseline dependency graph is ../index.json. Each node points to its numbered children, with 0 omitted when forming the first level. baseline-spine.json records the exact outer source pins. For replaced descendants use their actual receipt or kit lineage. The source index alone is not an acceptance ledger.

Run `python3 audit.py` in this directory. The script verifies the digest, every baseline parent chain and direct child, then reconciles the published acceptance overlay and the named recursive seals in route.json. It checks the existing evidence summaries without replaying Lean. It does not replace the original raw verdict audits. Of 47,801 registered positions, 5,146 are covered by evidence and 42,655 remain outside these seals. The original is open.

## Route to the original

Only 4242244 prevents the already checked outer reductions at 424224 → 42422 → 4242 → 424 → 42 → 4 → 0 from closing. Their other children are covered. Preserve their existing reductions and recursively compose them when the last child is complete. The following table is the entire unresolved frontier. Sizes include pending joins within each row.

|Direct child of 4242244|Outstanding inputs|Pending including that child|
|---|---|---:|
|42422441|Direct coverage proof|1|
|42422442|001247 sealed. 003356 (424224422) needs 7,178. 012347 (424224423) needs 3,361.|10,540|
|42422443|012556, 033355 and 112466 need 3,706, 6,999 and 4,817 respectively.|15,523|
|42422444|123555 and 333356 need 12,724 and 3,865 respectively.|16,590|

One final reduction at 4242244 brings the total to 42,655. The counts refer to the current tree. They do not imply a separate runner per node or a lower bound on possible future proof sizes.

The shortest donor to finish is 012347. Its children 3 and 4 are sealed. Child 2 needs 425 checks including its join, and child 1 needs 2,935 including its join. Their common parent is the last of the 3,361. Child 2 already has 23 and 24 sealed. Use [the held 22 and 21 selectors](../indexed/424224-plan/012347/actions/4242244232/held21-22/README.md) first, preserving the 193 sealed nodes. Child 1 consists of 11 (1,123), 12 (551), 13 (753) and 14 (507), plus its parent. The shortest complete child is 14. Within 14 the four subtrees have sizes 95, 217, 122 and 72. This stage takes the 72-node subtree 424224423144. It is disjoint from all of 21, 22, 23 and 24.

## Static staging and handoff

The source kit is pinned at 4dce5179fa809225a2f3b61ea1c6e40f69ec0499 under checkpoints/q7-derived/even42422/original-route/kit. cases.json gives ordered input paths. scope.json gives the exact target, source SHA-256, ordered ancestor SHA-256 list, folded chain, children and static lint digest. SHA256SUMS itself hashes to c7f3007e783679230e3c977fd8bb6ec522d35d74650ac0d253dd59e76a2f8ae4. All 73 sources passed tools/lint.py with their staged ancestors on 26b4f6bc54ca49aa93a9f51111849daac01d9519. No kernel, runtime guard or official verdict is claimed.

The coverage source is unchanged from checkpoints/q7-even-emergency. For 144 the existing [published materializer](../indexed/424224-plan/joint-42422442/README.md) took root 424224423 and prefix 424224423144 with --emit. The 75 rows including three enclosing ancestors matched the original joint manifest exactly, with no issues. The shared bank at 424224423 has SHA-256 825c60f0a6d3792bb8f67b2a9269b283082abcf8fdb491a076320ba8576d9c2d, identical to the sealed branches. The emitter reported 12,810 local uses over 47 rewritten proofs and 592,984 bytes saved. No arbitrary sibling import, new claim, SAT search or solver replay was used.

Only after fresh allocation and deduplication, validate the exact runner and require `PLAN_ONLY=1 bash held.sh SELECTOR 0` to reproduce its pinned plan digest. The numeric selectors 42422441, 4242244231441 and 4242244231442 select 1, 19 and 36 obligations. Selector 424224423144b combines 1443 and 1444 (13 and 3). The b suffix is not a proposition ID. All four plans are disjoint. The 144 join is physically excluded until all 71 descendants have strict receipts. audit-staged.py accepts the kit path followed by numeric job-ID JSON files of accepted raw records in the prior format. It reports the two roots independently.

Eight earlier warm groups averaged 455 seconds setup and 192.8 seconds per target after setup. This suggests about 69, 123 and 59 minutes for the three child groups before the 144 join, assuming parallel slots and similar work. This estimate excludes queue time and failures. The same extrapolation for the entire residual graph would be about 2,285 worker-hours before setup. It is a capacity scenario only, since most remaining donors have no measured timings under the new bank method. No extra workers or paid runtime have been requested.
