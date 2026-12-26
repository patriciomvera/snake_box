# C5.H2.H1 & C5.H2.H2 (`reuse5`) — Source-Only Delivery Roots, Reproducible Generators & Batch Manifests

Base commit: `380ce655d7e755c415bd973c3cccb572d789b1cc` (`patriciomvera/snake_box`).  
Branch: `c5-h2-delivery-roots` (independent branch; `main`, checker, C4, C6, and `square5_delivery0` untouched).

## 1. Contents (Roots + Generators + Manifests Only)

Per delivery policy, the 7,792 generated tree files for `H1` (Puerto 61, 3,181 files, 515.97 MiB) and `H2` (`ZH5`, 4,611 files, 602.51 MiB) are **not** committed here and are **not** duplicated for `H2` (`reuse5` reuses the exact same 4 premises `H1..H4`). They are archived privately (`all_7794.sha256` SHA-256: `a3b07685c11b9c3d9a3bb4b1851d0ceb8e1f11e4e27a221c5a7dc39af56f4670`) and are 100% deterministically reproducible from the scripts and manifests below.

| Artifact | Path | Size | SHA-256 |
|---|---|---:|---|
| Root `C5.H2.H1.R1` | `roots/c5_h2_h1/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.lean` | 77,611 B | `2f489f0e3d7cd19fa5e90e2a8ba570423da0696c2659db66c0a374747e56c295` |
| Root `C5.H2.H2.R1` (`reuse5`) | `roots/reuse5_h2/reductions/SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.lean` | 85,343 B | `dc3b8bf950eba7c4b8ee5ca6d945d38a4bdda0159eb4bc0fb93a1f4daf5fe5df` |

Both roots have **4 identical hypotheses** (`H1..H4`, 711–865 chars each, ≤ 2,000 chars, ≤ 512 KiB, 0 `sorry`/`admit`/`axiom`, 0 private imports) and close 4 triangle-containing residuals directly inside `R1`/`R2` via `¬Tri` invariance under `move_iso`: `(31,20)`, `(7,20)`, `(31,36)`, `(21,24)`.

## 2. Deterministic Regeneration of `H1` (3,181 files) and `H2` (4,611 files)

Required private input backups (verified against `manifests/available.sha256`):
- `F61-checked.zip` (contains `p.cnf`, `p.lrat` — 100% pure RUP)
- `Higher-5.zip` (contains `H5/p.cnf`, `H5/p.lrat` — 100% pure RUP)

```bash
# 1. Compile native DAG splitters
gcc -O3 -o split_f61 scripts/split_f61.c
gcc -O3 -o split_zh5 scripts/split_zh5.c

# 2. Extract DAGs, partition into <= 512 KiB Replay.Compact leaves, and emit source-only trees
python3 scripts/dump_f61_dag.py && ./split_f61 && python3 scripts/emit_f61_tree.py
python3 scripts/dump_zh5_dag.py && ./split_zh5 && python3 scripts/emit_zh5_tree.py

# 3. Verify 100% of generated files against manifests + structural/replay checks
python3 scripts/verify_all_delivery.py
sha256sum -c manifests/h1_tree.sha256
sha256sum -c manifests/h2_tree.sha256
```

## 3. Batch Verification Plan (`q7-terminal`, Leaf → Parent Order)

Each batch manifest is a closed subtree partition ordered strictly bottom-up (leaves before parent reductions, 0 dependency violations):
- **`H1` (Puerto 61, 3,181 files, 515.97 MiB)**: **16 batches** (`manifests/h1_batches.json`, `manifests/batches_h1/h1_batch_01..16.sha256`, 41–300 files per subtree batch + 19 spine reductions in batch 16).
- **`H2` (`ZH5`, 4,611 files, 602.51 MiB)**: **20 batches** (`manifests/h2_batches.json`, `manifests/batches_h2/h2_batch_01..20.sha256`, 81–345 files per subtree batch + 27 spine reductions in batch 20).

## 4. `H3` Bridge to Already-Accepted `square5_delivery` Proofs

Hypothesis `H3` (`∀ y ∈ [21, 31], [0, 12, 48, 60, y] → False`, 745 chars) is the exact conjunction of `square5_delivery2` (`y = 21`) and `square5_delivery3` (`y = 31`) already defined in `checkpoints/q7-terminal/cases.json` and `checkpoints/q7-derived/delivery17/`:
- **Already `accepted` (18 receipts in `delivery17/`)**: `square5_delivery0` (root for `C5.H2.H2`), `square5_delivery1` (reduces `C5.H2.H2` to `y ∈ [21, 31]`), `square5_delivery2` (root reduction for `y = 21`), plus 15 internal reductions under `square5_delivery24*`.
- **Pending in `q7-terminal/cases.json`** (do not duplicate; reuse directly): 905 entries under `square5_delivery2*` (`y = 21`) and 96 entries under `square5_delivery3*` (`y = 31`), plus 13 queue entries under `3*` (`square5_delivery32/33/34`, `312/313/314`, `311442..311444`, `311441432..31144144`) listed in `DELIVERY-QUEUE.md` but not yet present in `cases.json`.
- See `manifests/square5_bridge.json` for exact receipt paths and counts.

## 5. `H4` Audit (15 Triangle-Free Residual Pairs)

Full audit across `patriciomvera/snake_box @ 380ce655` (25,014 `.lean` files, 2,988 distinct 5-port sets in $Q_6$, modulo $|B_6| = 46,080$) and all 4 backup ZIPs (`F61-checked.zip`, `Five-checked.zip` including all 18 nested ZIPs, `Higher-5.zip`, `WindowBank.zip`):
- **0 of 15** pairs are $B_6$-isometric to any 5-port certificate already in `snake_box @ 380ce655`.
- **0 additional LRAT traces** exist in `Five-checked.zip` or `WindowBank.zip`.
- Parity-split empty-column analysis (all 15 pairs have parity `(3 even, 2 odd)`, `diff ∈ {-2, 0}`):
  - **6 tight pairs** (`(31,35),(31,37),(21,11),(21,26),(21,41),(21,42)`): `|N(S)| = 26`, forcing ≥ 16 empty columns inside `N(S)` out of 17 total (**slack = 1** in the 33-vertex complement `rem`).
  - **9 looser pairs** (`(31,7),(31,19),(31,21),(31,55),(21,7),(21,22),(21,25),(7,11),(7,19)`): `|N(S)| = 24`, forcing ≥ 14 empty columns inside `N(S)` (**slack = 3** in `rem` of size 35).
- Without new SAT search, closing `H4` requires the 3 missing LRAT traces:
  - `five/Trace-127.zip` (`b652626df39dbeb247c1bb9be7f554d4a9fac1052918adba76498090edc1ef94`)
  - `five/Trace-1221.zip` (`d45aa2ea2a5914b39559e0180487f37f23ea4fcac124586a41c465ba1db47644`)
  - `five/Trace-1231.zip` (`f157b45b2ff6d72841538932e30b7243d0127a532944794c2554a9175617f8fd`)

## 6. Incremental Closure Update: `H4` (15/15 UNSAT) & `square5_delivery3` (13/13 Missing Children)

Branch: `c5-h4-sq3-closure` (descends directly from `22934e677dde458cabadb313e4a44957a8b77e30`; `main`, `c5-h2-delivery-roots`, checker, C4, C6, and `square5_delivery0` untouched).

### 6.1 `square5_delivery3` — 13/13 Missing Children Closed in Lean
- **2,257 Lean files** (1,122 reductions + 1,135 leaves; max leaf 322,780 B ≤ 512 KiB; max hyp 1,417 chars ≤ 2,000; 0 `sorry`/`admit`/`axiom`/`native_decide`; 0 structural violations).
- **8 bottom-up batches**: `manifests/sq3_batches.json`, `manifests/batches_sq3/sq3_batch_01..08.sha256`.
- **Manifest**: `manifests/sq3_missing_2257.sha256` (SHA-256: `b5b34c0d8315eb0802e0cc1dd12e3d01ebe8f8b27f9e41d85f61820bfad95af9`).
- **Private archive** (not in Git): `c5_sq3_missing_2257_2026-12-26.tar.gz` (56,517,060 B, SHA-256: `b676a45e12423a5dae7b80bb237da5b8c1029bfe7bd7110f18ddf7bcd798314f`).

### 6.2 `H4` — 15/15 Residual Pairs Proved UNSAT (6/6 Slack-1 Emitted in Lean + 9/9 Slack-3 RUP-Verified LRAT)
- **5 H4 Decomposition Root Reductions** committed in `roots/c5_h4/reductions/` (`H4.R1` + `H4.R1.H1..H4.R1`, 22.5 KiB total, `manifests/h4_roots.sha256`), splitting all 15 residual pairs cleanly into 4 groups of 3–4 hypotheses matching `C5.H2.H1.R1.H4` in exact list order.
- **6/6 Slack-1 Pairs Closed in Lean** (`(21,11),(21,26),(21,41),(21,42),(31,35),(31,37)`): **11,202 Lean files** (5,598 reductions + 5,604 leaves; max leaf 306,663 B ≤ 512 KiB; max hyp 1,183 chars ≤ 2,000; 0 violations).
  - **38 bottom-up batches** (including the 5 decomposition roots = 11,207 files): `manifests/h4_s1_batches.json`, `manifests/batches_h4_s1/h4_s1_batch_01..38.sha256`.
  - **Manifest**: `manifests/h4_s1_11207.sha256` (SHA-256: `712778747f024027a8a56b28e97fda308028eb76ed519e1bf4efd879e1cb6294`).
  - **Private archive** (not in Git): `c5_h4_s1_11207_2026-12-26.tar.gz` (355,133,184 B, SHA-256: `1e71bc3a8a8301c3f63508307f093a5f23dcadece34f6e3e82286e8d114adc41`).
- **9/9 Slack-3 Pairs Proved UNSAT & 100% RUP-Verified to `⊥`** (`(31,55),(31,7),(31,19),(31,21),(21,7),(21,22),(21,25),(7,11),(7,19)`):
  - `H4_S3_31_55`: `nv=280` (pure odd PoolCut, 2,743,120 live DAG steps — directly emittable with `W=9`).
  - 8 `compact_s3` pairs: `nv=501` (combined `bad_odd + bad_even <= 3` sequential counter, 3.03M–3.83M live DAG steps each; requires extending `CertH5.Sinz` and smoke-testing 1 leaf on Lean 4.33.1 CI before emitting ~30k leaves).
  - **Manifest**: `manifests/h4_s3_lrat_27.sha256` (SHA-256: `a24c378c66300b72c295d5fcf91a569cb368548ceec2e95059b89ac6a343ff73`).
  - **Private archive** (not in Git): `c5_h4_s3_lrat_9cases_2026-12-26.tar.gz` (120,990,471 B, SHA-256: `37cb5ebc6781e41290b66c49590f4d379a68252d7b2a18aaa65c4d7b84bd6458`).
