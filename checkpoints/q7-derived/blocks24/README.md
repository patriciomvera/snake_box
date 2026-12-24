# C3.H1 delivery tests

The original three propositions are the units of credit. A staged bridge needs all four checked children. No upstream submissions are included.

H2 and H4 use the original 348 depth-nine states. The routing statistic is the mask of the first ten vertices after normalization. Two-bit lookups in the reduction encode one of four labels, with modulo collisions constrained to one block. The child proves the exact equality of its filtered frontier and the projection of its own table. H2 uses the normalized C path and H4 the A path. Shared affine donors are co-located. The balance estimate uses the 24 runner measurements for H2 where available and their mean for unmeasured nodes. H4 has only a single sampled row. Co-location takes priority over the cost model. Large differences in donor cost are possible.

The archived H3 rows connect all 805 donors. Instead, the rank intervals 1–3, 4–6, 7–9, 10–11 divide the original witnesses. The smaller of the two archived component sizes predicts a donor's rank for packaging only. Each proof must still verify coverage by the restricted recurrence and every required affine transfer. Slice3.collects justifies restricting the recurrence using the lower rank capacity before expanding a shared prefix.

Use sparse paths checkpoints/q7-terminal and checkpoints/q7-derived/blocks24. From the latter, python3 verify.py checks receipts. With arguments FAMILY_NUMBER NEW_DIRECTORY it exports only a complete five-file group. For replay, use the job revision and .github/workflows/q7-terminal.yml, with GROUP set to the job name, warm pinned dependencies and cap3.sh. The Linux cgroup covers checkout staging, the official client and Lean. Its limit is 12 GiB with no swap. GNU time maximum RSS is reported separately. Ancestors are staged for tests and must land before submission.

* [c3_block4_2](https://github.com/patriciomvera/snake_box/actions/runs/51465966061/job/159042846339) accepted · [receipt](c3_block4_2.json)

* [c3_block2_2](https://github.com/patriciomvera/snake_box/actions/runs/51465966061/job/159042846824) accepted · [receipt](c3_block2_2.json)

[Rank-window kernel measurements and Lean lemmas](band-profile/METHOD.md) cover a diagnostic subset only.

* [c3_block2_0](https://github.com/patriciomvera/snake_box/actions/runs/51469348672/job/159054278837) accepted · [receipt](c3_block2_0.json)

* [c3_block4_0](https://github.com/patriciomvera/snake_box/actions/runs/51469348672/job/159054279163) accepted · [receipt](c3_block4_0.json)

* [c3_block4_3](https://github.com/patriciomvera/snake_box/actions/runs/51469348672/job/159054279172) accepted · [receipt](c3_block4_3.json)

* [c3_block4_4](https://github.com/patriciomvera/snake_box/actions/runs/51469348672/job/159054279323) accepted · [receipt](c3_block4_4.json)

* [c3_block2_3](https://github.com/patriciomvera/snake_box/actions/runs/51469348672/job/159054279066) accepted · [receipt](c3_block2_3.json)

* [c3_block2_4](https://github.com/patriciomvera/snake_box/actions/runs/51469348672/job/159054279181) accepted · [receipt](c3_block2_4.json)

[Coverage, donor equivalence and routing checks](routing-checks/) contain diagnostic audits and the three later interrupted jobs.

## Verified delivery status

Each original proposition needs its bridge and four complete children. Only accepted official receipts count. All runs used pinned proposed ancestors. Hold submission until the actual ancestors land unchanged.

| Original | Accepted files | Outstanding check |
|---|---|---|
| C3.H1.H2 | Bridge and all four children | None |
| C3.H1.H3 | Bridge, 1-3, 4-6, 7-9, 10-11 | None |
| C3.H1.H4 | Parent bridge, children 2-4, [child 1 bridge and both proofs](SPLIT4.md) | None |

The initial failed attempts exited 137 within the 12 GiB, zero-swap scope. There is no definitive failing declaration in those logs. Neither the local component checks nor the separate conditional dispatch audits count as a complete proof. The revised files use synchronized theorem groups and matching balanced list and proof trees.

From the checkpoint root, verify with `python3 checkpoints/q7-derived/blocks24/verify.py`. For H4 use [the two-stage exporter](SPLIT4.md). Export a complete unsplit family by passing its number and a fresh output directory as the two arguments. H2 and H3 each use four proofs and one reduction. H4 has two ordered batches. No upstream submission has been made from this batch.

### C3.H1.H2

[Child 1](https://github.com/patriciomvera/snake_box/actions/runs/51484628746/job/159105333178) passed in 8:51.20 wall time at 8.90 GiB peak under the 12 GiB cap. [Receipt](c3_block2_1.json) · [Diagnostic samples](child-one/) · [Batch hashes](H2.sha256)

The bridge and children 2–4 match 44dbc1f byte for byte. Hold the batch until its ancestors land unchanged. From the repository root run

```sh
python3 checkpoints/q7-derived/blocks24/verify.py 2 out2
(cd out2 && sha256sum -c ../checkpoints/q7-derived/blocks24/H2.sha256)
```

* [c3_block4_1](https://github.com/patriciomvera/snake_box/actions/runs/51486563521/job/159111750838) rejected · [receipt](attempt-159111750838.json)

* [c3_split4_0](https://github.com/patriciomvera/snake_box/actions/runs/51493011430/job/159133177746) accepted · [receipt](c3_split4_0.json)

* [c3_split4_1](https://github.com/patriciomvera/snake_box/actions/runs/51493011430/job/159133177742) accepted · [receipt](c3_split4_1.json)

* [c3_split4_2](https://github.com/patriciomvera/snake_box/actions/runs/51493011430/job/159133177281) accepted · [receipt](c3_split4_2.json)

* [c3_block3_3](https://github.com/patriciomvera/snake_box/actions/runs/51497731862/job/159148586771) accepted · [receipt](c3_block3_3.json)

### H3 rank delivery

[Profiles and diagnostic scopes](rank-seven-nine/) cover the third child. Each of the four standalone sources has the full 348-row frontier. The ranks are disjoint and use 230, 269, 154 and 152 distinct donor certificates, respectively. The proof of the parent needs all four. The rank checks in [audit_ranks.py](audit_ranks.py) use only the public sources. Run the script in this folder. The timings below are the Lean phase, and the peak is for the full no-swap scope.

| Rank | Verdict | Lean seconds | Peak GiB |
|---|---|---:|---:|
| [Bridge](https://github.com/patriciomvera/snake_box/actions/runs/51501851186/job/159162089208) | [accepted](c3_block3_0.json) | 6.39 | 8.91 |
| [1-3](https://github.com/patriciomvera/snake_box/actions/runs/51501851186/job/159162089271) | [accepted](c3_block3_1.json) | 1130.48 | 8.91 |
| [4-6](https://github.com/patriciomvera/snake_box/actions/runs/51501851186/job/159162089219) | [accepted](c3_block3_2.json) | 1432.39 | 8.90 |
| [7-9](https://github.com/patriciomvera/snake_box/actions/runs/51497731862/job/159148586771) | [accepted](c3_block3_3.json) | 1182.82 | 8.87 |
| [10-11](https://github.com/patriciomvera/snake_box/actions/runs/51501851186/job/159162088840) | [accepted](c3_block3_4.json) | 1744.92 | 9.08 |
