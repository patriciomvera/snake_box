# Exact direct-RUP donor root bridge for C6 (not LtS accepted)

The generic root-link theorem DonorSeed.Rule.sound and DonorSeed.sound
passed stock Lean 4.33.1 in 2.04 s; both axioms precisely
propext, Classical.choice, Quot.sound. This proves validity of each
model-bound root rule with checked finite data, not the concrete complete
root tables or R7/R21 donor refutations. No new SAT or path search.

The six shallow missing propositions from pair6_delivery2/3 are recorded
in shallow-targets.json (121 exact source clauses). Source SHA-256:
pair6_delivery2 3bf1df9cd81f993f1cfe6050896c787836ec319bdeda91f6ee691a6b9a262664;
pair6_delivery3 8068c94fa2f230a26ec690fe0b6cfa996ef160142ce40918cb7b3361125831ce.
The direct audit streams the exact archived LRAT, finds every direct root
or input learned clause subsuming each target, computes exact reachable
ordered hint closures, chooses minimum by additions/hints/roots among
those candidates, and preserves group unions. This is a minimum among
direct archived candidates, not a general lower bound on all possible
proofs. The full empty refutation is a fallback.

| Exact target | Clauses | Direct RUP additions | Ordered hints |
|---|---:|---:|---:|
| R7 group21 | 14 | 262,043 | 6,420,305 |
| R7 group22 | 21 | 262,050 | 6,420,323 |
| R21 group31 | 9 | 253,263 | 6,307,390 |
| R21 group32 | 12 | 253,267 | 6,307,437 |
| R21 group33 | 25 | 252,918 | 6,304,603 |
| R21 group34 | 40 | 252,916 | 6,304,573 |
| R7 full empty | 1 | 262,048 | 6,420,319 |
| R21 full empty | 1 | 253,271 | 6,307,446 |

R7 exact direct proof uses 6,654 original CNF roots; R21 7,217.
These are actual direct positive-hint LRAT units, not expanded binary nodes.
Even one missing group essentially needs the full donor refutation.
Existing parent reduction files contain only H and conditional main,
no unconditional shared theorem. Genuine ancestor helper reuse may avoid
repeating verified results, but no lawful compact interface for the large
live frontier under 2,000-character H limit has been demonstrated.

## Reproduce on dedicated isolated worker

Use exact archived Q7-six-R7-regenerated-LRAT.tar.zst and R21 counterpart,
original archive manifests in parent checkpoint. Extract exact CNF/LRAT
members; validate hashes. Both descriptor arrays (all 53,915 root rows
per CNF) are pinned by hash in emit_donor_project.py and by root mapping
audit cbc56c453d483ca6b22c51a443d9b1ac3e12a958 at
checkpoints/q7-derived/c6-triangle-reuse/model/donor_root_rules.py.
The two arrays and full per-target measurements are private, backed up in
Q7-C6-direct-donor-descriptors-metrics.zip, SHA-256
b2fc3eadfeea10d314eb5567ef6a3bd730243f2fddab7e82610ae7776c68cb85.
No raw LRAT or descriptor payload is published here.

Use exact public ForkEvidence.lean, SixRootModel.lean and RupReplay5.lean
from cbc56c45 model/direct-rup folders; gen_rup_chunks.py from 793d3329
checkpoints/q7-derived/c5-triangle/direct-rup. Copy DonorSeed.lean and
emit_donor_project.py alongside those inputs. Lean 4.33.1 commit
819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Fresh-source build only:

    python emit_donor_project.py R21 exactR21.cnf exactR21.lrat R21-descriptors.json new-output/R21

Source generator pins input hashes, actual reachable direct RUP counts,
cross-block provider list equality, source length, 32-root data/physical
groups and independent B stores (max200 additions, normally <=1800 hints).
The resulting exact final theorem is Banned 6 [0,12,48,21]; invoke R7
analogously. The generator was syntax checked, not used to emit the
complete thousands of source modules or verify those modules on the
shared cloud. No result is claimed until each root data check, B kernel
check, exact A provider mapping, final theorem and permitted-axiom audit
pass from source. Consider sibling's D/A/B/J import layout to avoid repeated
proof imports. Use a dedicated worker, not another blind queue.

A real C4 1,800-hint B data packet passed in 5.37 s at -M2400;
this is a measurement on another certificate, not a donor verdict or
guaranteed timing. At that scale each full donor requires >3,500 B blocks
and ~5h serial data checks alone, before assembly. Complete exact modular
source support requires a maintainer-approved format. This checkpoint
makes no checker changes, upstream submission or new original credit.
