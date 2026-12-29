# SPLIT — proposed parallel checking split for C5.H2.H1

**UNVERIFIED — source only, no checker receipt**

All packages under `checkpoints/juanito-c5-c7/packages/` are source-only. Nothing here has been checked by the official checker `26b4f6bc54ca49aa93a9f51111849daac01d9519`. Allocation is a proposal; nothing is reserved until Kai confirms on issue #1.

## Packages (sources included)

| package | scope | subtree nodes | included | excluded (already accepted) | included source bytes | package dir bytes |
|---|---|---:|---:|---:|---:|---:|
| `zh5_R1_H1_R1_H2_R1_H4` | ZH5.R1.H1.R1.H2.R1.H4 | 339 | 338 | 1 | 75629385 | 77283536 |
| `zh5_R1_H2` | ZH5.R1.H2 | 941 | 939 | 2 | 215532077 | 219834642 |
| `zh5_R1_H3` | ZH5.R1.H3 | 310 | 308 | 2 | 65801443 | 67105160 |
| `zh5_R1_H4` | ZH5.R1.H4 | 1710 | 1708 | 2 | 373437819 | 381479806 |
| **total** | | | **3293** | **7** | **730400724** | |

## Proposed split

- **Juanito (active, running):** `ZH5.R1.H1.R1.H2.R1.H1` (entire subtree). Not packaged; active claim.
- **Juanito, next serial work:** nothing else claimed by default.
- **Reservable for Kai's workers:** all packaged scopes — `zh5_R1_H1_R1_H2_R1_H4`, `zh5_R1_H2`, `zh5_R1_H3`, `zh5_R1_H4` — and, once their sources exist in validated form, the 15 remaining F61 subtrees (inventory only for now).
- **Juanito continues serially** on whichever of those Kai does not allocate, starting with `ZH5.R1.H1.R1.H2.R1.H4`.
- Packages are disjoint by target (checked: no target and no tag appears in two packages).

## Off-limits (not packaged, not touched)

All of C7; C5.H2.H2; C5.H1.H1; C5.H1.H2; P40331; C5.H2.H1.R1.H4 (Kai's).

## F61: 15 remaining depth-3 subtrees (inventory only, no sources)

`F61.R1.H1.R1.H2` is sealed (commit d9f87f74) and is not listed. Inventory: `inventories/f61_remaining_15_inventory.json` (targets + ancestry, no sources).

| subtree | nodes total | reductions present | proofs present | leaf sources missing | present source bytes | already accepted |
|---|---:|---:|---:|---:|---:|---:|
| F61.R1.H1.R1.H1 | 55 | 19 | 4 | 32 | 1130231 | 0 |
| F61.R1.H1.R1.H3 | 102 | 33 | 4 | 65 | 1273800 | 0 |
| F61.R1.H1.R1.H4 | 431 | 142 | 4 | 285 | 1648904 | 0 |
| F61.R1.H2.R1.H1 | 73 | 25 | 4 | 44 | 1143289 | 0 |
| F61.R1.H2.R1.H2 | 109 | 37 | 4 | 68 | 1272331 | 0 |
| F61.R1.H2.R1.H3 | 203 | 68 | 4 | 131 | 1361243 | 0 |
| F61.R1.H2.R1.H4 | 341 | 114 | 4 | 223 | 1501910 | 0 |
| F61.R1.H3.R1.H1 | 115 | 37 | 4 | 74 | 1266641 | 0 |
| F61.R1.H3.R1.H2 | 546 | 183 | 4 | 359 | 1743252 | 0 |
| F61.R1.H3.R1.H3 | 23 | 8 | 4 | 11 | 1056126 | 0 |
| F61.R1.H3.R1.H4 | 36 | 12 | 4 | 20 | 1080423 | 0 |
| F61.R1.H4.R1.H1 | 92 | 32 | 4 | 56 | 1271530 | 0 |
| F61.R1.H4.R1.H2 | 17 | 6 | 4 | 7 | 1081244 | 0 |
| F61.R1.H4.R1.H3 | 231 | 79 | 4 | 148 | 1403553 | 0 |
| F61.R1.H4.R1.H4 | 34 | 12 | 4 | 18 | 1075481 | 0 |
| **total** | **2408** | **807** | **60** | **1541** | **19309958** | |

Why F61 sources were not packaged: The current scripts/emit_indexed_bank_f61.py does not reproduce the stored validated F61 proof sources: re-emitting all 16 depth-3 subtrees to /tmp reproduced all 810 reductions byte-identically but 0 of the 64 stored proofs (16 compact H1 phys->bank proofs and 48 sample/sealed leaves, which were compacted / splice4-chunked after emission; e.g. the stored H3.R1.H2 H1 proof is 492,496 B while the emitter produced 506,793 B, over the 500,000 B target). The post-processing that produced the stored proofs is not in the validated emitter files, so F61 leaf sources for the missing leaves cannot be produced here with the validated library unchanged.

## Other uncovered parts of C5.H2.H1 (list only)

- `C5.H2.H1.R1.H1` (geometry cut, ports 7/21/31/61): not sealed. Its 3-way reduction `C5.H2.H1.R1.H1.R1` is accepted; the three children `C5.H2.H1.R1.H1.R1.H1`, `.H2`, `.H3` have only rejected receipts (30-min timeouts; v2 sources in `proofs_h1_v2/` were lint-only).
- Inside `ZH5.R1.H1`, apart from the active claim `ZH5.R1.H1.R1.H2.R1.H1` and the packaged `ZH5.R1.H1.R1.H2.R1.H4`: `ZH5.R1.H1.R1.H2.R1.H2` (22/22 accepted) and `ZH5.R1.H1.R1.H2.R1.H3` (48/48 accepted) are sealed; the upper nodes `ZH5.R1.H1.R1` (RootBank), `ZH5.R1.H1.R1.H1` (H1 phys→bank) and `ZH5.R1.H1.R1.H2.R1` are accepted. No other uncovered node was identified there.
- `ZH5.R1` itself is accepted.
