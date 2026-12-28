# Auditoría de cierre de TripleA, incorporación a C7 y obligaciones U pendientes

Auditoría de solo lectura. No se ejecutó Lean, no se repitió ninguna búsqueda SAT o combinatoria y no se tocó ninguna hoja de TripleA.

- Instantánea: 2026-12-28 14:49 America/Santiago
- Checker oficial: `26b4f6bc54ca49aa93a9f51111849daac01d9519` (Lean 4.33.1, límite 524288 B)
- Rama de publicación: `checkpoint/juanito-c5-c7`

## Referencias

| Ref | SHA |
|---|---|
| `main` | `63719f98a088e463daa4d100e1d7e040ce2d0972` |
| `checkpoint/juanito-c5-c7_before_this_audit` | `e6a8fe4f673f47e8ba88d197c36c87c5ab06036e` |
| `checkpoint/q7-triplea-free-receiver` | `f660dac1a50bc4ea26f11ba7cf461aa2897e6e1b` |
| `checkpoint/c7-tripleb-h1h2h4` | `1a8c73c8bbcd33a4e84dbcf4b9fb9f62f0b736f4` |
| `checkpoint/q7-tripb-h3h3-h3h4-raw-20261228` | `c328b9c3147d40bb91366aecd8f37f3b655de767` |
| `checkpoint/u60a21-source-delivery-v1` | `d4e26af821048d890e48db8ca135e93f30125b98` |
| `checkpoint/c7-profile-h3-repair` | `d1b37d2c82d5785968f3ddf16e68b1be07207ac0` |
| `tripleA_top_reduction_receipt_ref` | `81b103cf0ade79f0d16acca9b7859cc25f79089d` |

The working clone fetch refspec covers only checkpoint/juanito-c5-c7. Other heads were read with git ls-remote and the GitHub contents/tree API.

## TripleA → C7

Raíz TripleA: `SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`.

H1 of accepted v22_R1_H2_R1 (triple split TripleA [6,40,48] / TripleB [0,3,63]).

El script de sello cuenta **264** hojas internas originales: H1 61, H2 72, H3 103, H4 28.

| Nodo | Estado | Evidencia |
|---|---|---|
| reducción superior `...H1.R1` | aceptada, 4 hipótesis | recibo `81b103cf0ade79f0d16acca9b7859cc25f79089d` |
| reducción H3 `...H1.R1.H3.R1` | aceptada, 4 hipótesis | mismo recibo |
| H1 | sellada | `whole-H1-complete-major.json`, commit `d6e4ed88183a`, 61 hojas |
| H2 | sellada | `whole-H2-complete-major.json`, commit `d0da2f3d8ca9`, 72 hojas |
| H4 | sellada | `whole-H4-complete-major.json`, commit `28177fdd39df`, 28 hojas |
| H3.H2 | sellada | `hf-0164-xl-j1/hf-0164-xl-complete-parent.json`, 9 hojas |
| H3.H3 | sellada | `H3H3-bounded/hf-H3H3-complete-parent.json`, commit `fa5e806f0e73`, 35 hojas |
| H3.H4 | sellada | `H3H4-bounded/hf-H3H4-complete-parent.json`, commit `24e05de18acd`, 32 hojas, 74/74 recibos |
| H3.H1 | abierta, exclusiva de Kai | 47/60 recibos en `f660dac1a50b`; falta `hf-H3H1-complete-parent.json` |
| H3 mayor | no sellada | `seal-H3-major.py` existe; espera solo el sello de H3.H1 |
| raíz TripleA | no sellada | `whole-TripleA-complete-root.json` ausente; `seal-TripleA-top.py` existe |

Recibos H3.H1 que faltan (13), todos de Kai:

- `repair_0131_03_00`
- `repair_0131_06_00`
- `repair_0133_00_00`
- `repair_0133_03_00`
- `repair_0133_04_00`
- `repair_0140_05_00`
- `repair_0141_00_00`
- `repair_0141_03_00`
- `repair_0141_04_00`
- `repair_0145_01_00`
- `repair_0156_14_00`
- `repair_0156_15_00`
- `repair_0156_16_00`

`tripa_0150` ya tiene 4/4 recibos, pero el sello del padre H3.H1 todavía no está publicado.

Cadena ascendente:

- 264 original internal leaves -> majors H1/H2/H3/H4
- accepted top reduction SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1 joins H1,H2,H3,H4
- TripleA root SnakeInBox.snake_small_dimensions.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1 is H1 of accepted v22_R1_H2_R1
- v22_R1 joins groups H1, triples H2, geometry H3 into vseven_delivery22
- accepted parent reductions vseven_delivery0, vseven_delivery2 join delivery22 into C7.H1.H2

**Conclusión de cableado:** Once Kai finishes the 13 missing H3.H1 receipts, the existing seal scripts assemble H3.H1, H3 major, and the TripleA root. No intermediate Lean glue file is missing between the TripleA root and C7. The seal script records that fixed-40 original C7 credit still requires the separate outer C7 tree (TripleB, U60a21 reconciliation, ten U groups).

No falta ningún archivo Lean intermedio entre la raíz de TripleA y C7. Lo que falta es el sello de ensamblaje, que los scripts ya publicados producen a partir de recibos existentes.

## Obligaciones de C7 y U pendientes

| Obligación | Estado | Dueño | Respaldo existente | Falta exacta |
|---|---|---|---|---|
| C7.H1.H2 | open | shared | outer reductions accepted | delivery22 children listed below, plus incorporation of sealed U60a21 parent21 |
| vseven_delivery1 | closed 5/5 | closed | accepted receipts | — |
| vseven_delivery21 / U60a21 parent | sealed COMPLETE subtree; accepted_original_credit false | Kai; audit only | sealed official sources on checkpoint/u60a21-source-delivery-v1; local box certificate backup already consumed | maintainer-approved identical-statement reconciliation into v22 H2 and C7.H2.H2 donor H2; fallback retarget prototype is static only and not checker-tested |
| 211 | closed | Kai; audit only | seal 98ca5d06648c | — |
| 212 | closed | Kai; audit only | seal 703863d7903d | — |
| 213 | closed | Kai; audit only | seal 6b44163cce16 | — |
| 214 | closed 2097/2097 | Kai; audit only | seal b631a48a13e5 | — |
| v22 geometry H3 | accepted | closed | v22_R1_H3 sha256 8fadac5645b8285504ea5edf65fdad9d7fc2adc5cec80814057a951a0def8d92 | — |
| V36a33 group in v22 | accepted whole group | closed | 470493 B source sha256 c0573dff08292d8085af5fef9e1ea2f289d114f20c20773b10ef5051e36115f1 | — |
| U60a21 group in v22 (H2 of v22_R1_H1_R1) | statement identical to sealed parent21; not accepted at this ID | reconciliation, not a new search | sealed parent21 | identical-statement reconciliation record, or checked retarget |
| TripleA | not root-sealed; H1 H2 H4 H3.H2 H3.H3 H3.H4 sealed; H3.H1 47/60 | remaining H3.H1 exclusive to Kai | accepted top reductions and child seals; local box TripleA LRAT backup exists | repair_0131_03_00, repair_0131_06_00, repair_0133_00_00, repair_0133_03_00, repair_0133_04_00, repair_0140_05_00, repair_0141_00_00, repair_0141_03_00, repair_0141_04_00, repair_0145_01_00, repair_0156_14_00, repair_0156_15_00, repair_0156_16_00 |
| TripleB | root not sealed; many major children sealed; latest 1a8c73c8 sealed H2.H4.H4 and H4.H2.H2 children | Kai; audit only | child seals under checkpoints/q7-tripleb-delivery; local box TripleB LRAT backup exists | TripleB root seal and any still-open parent joins (no whole-TripleB complete-root file) |
| U20a13 | pending U; historical modular proof stubs in Git, not OMA-admissible | not exclusively assigned in the audited TripleA claims | none located on the box or in Git | `seven/U20a13-Checked.zip`; `seven/U20a13-Input.zip`; `seven/U20a13-Packets-01.zip`; `seven/U20a13-Packets-02.zip`; `seven/U20a13-Packets-03.zip`; `seven/U20a13.lrat.gz.001` |
| U20a19 | pending U; historical modular proof stubs in Git, not OMA-admissible | not exclusively assigned in the audited TripleA claims | none located on the box or in Git | `seven/U20a19-Checked.zip`; `seven/U20a19-Input.zip`; `seven/U20a19-Packets-01.zip`; `seven/U20a19-Packets-02.zip`; `seven/U20a19.lrat.gz.001` |
| U20a25 | pending U; historical modular proof stubs in Git, not OMA-admissible | not exclusively assigned in the audited TripleA claims | none located on the box or in Git | `seven/U20a25-Checked.zip`; `seven/U20a25-Input.zip`; `seven/U20a25-Packets-01.zip`; `seven/U20a25-Packets-02.zip`; `seven/U20a25.lrat.gz.001` |
| U20a7 | pending U; historical modular proof stubs in Git, not OMA-admissible | not exclusively assigned in the audited TripleA claims | none located on the box or in Git | `seven/U20a7-Checked.zip`; `seven/U20a7-Input.zip`; `seven/U20a7-Packets-01.zip`; `seven/U20a7-Packets-02.zip`; `seven/U20a7-Packets-03.zip`; `seven/U20a7-Packets-04.zip`; `seven/U20a7-Packets-05.zip`; `seven/U20a7-Packets-06.zip`; `seven/U20a7-Packets-07.zip`; `seven/U20a7-Packets-08.zip`; `seven/U20a7.lrat.gz.001`; `seven/U20a7.lrat.gz.002`; `seven/U20a7.lrat.gz.003` |
| U24a11 | pending U; historical modular proof stubs in Git, not OMA-admissible | not exclusively assigned in the audited TripleA claims | none located on the box or in Git | `seven/U24a11-Checked.zip`; `seven/U24a11-Input.zip`; `seven/U24a11-Packets-01.zip`; `seven/U24a11-Packets-02.zip`; `seven/U24a11.lrat.gz.001` |
| U24a7 | pending U; historical modular proof stubs in Git, not OMA-admissible | not exclusively assigned in the audited TripleA claims | none located on the box or in Git | `seven/U24a7-Checked.zip`; `seven/U24a7-Input.zip`; `seven/U24a7-Packets-01.zip`; `seven/U24a7-Packets-02.zip`; `seven/U24a7-Packets-03.zip`; `seven/U24a7-Packets-04.zip`; `seven/U24a7-Packets-05.zip`; `seven/U24a7-Packets-06.zip`; `seven/U24a7.lrat.gz.001`; `seven/U24a7.lrat.gz.002`; `seven/U24a7.lrat.gz.003` |
| U24a9 | pending U; historical modular proof stubs in Git, not OMA-admissible | not exclusively assigned in the audited TripleA claims | none located on the box or in Git | `seven/U24a9-Checked.zip`; `seven/U24a9-Input.zip`; `seven/U24a9-Packets-01.zip`; `seven/U24a9-Packets-02.zip`; `seven/U24a9-Packets-03.zip`; `seven/U24a9.lrat.gz.001` |
| U36a13 | pending U; historical modular proof stubs in Git, not OMA-admissible | not exclusively assigned in the audited TripleA claims | none located on the box or in Git | `seven/U36a13-Checked.zip`; `seven/U36a13-Input.zip`; `seven/U36a13-Packets-01.zip`; `seven/U36a13-Packets-02.zip`; `seven/U36a13-Packets-03.zip`; `seven/U36a13-Packets-04.zip`; `seven/U36a13-Packets-05.zip`; `seven/U36a13-Packets-06.zip`; `seven/U36a13-Packets-07.zip`; `seven/U36a13.lrat.gz.001`; `seven/U36a13.lrat.gz.002`; `seven/U36a13.lrat.gz.003` |
| U36a7 | pending U; historical modular proof stubs in Git, not OMA-admissible | not exclusively assigned in the audited TripleA claims | none located on the box or in Git | `seven/U36a7-Checked.zip`; `seven/U36a7-Input.zip`; `seven/U36a7-Packets-01.zip`; `seven/U36a7-Packets-02.zip`; `seven/U36a7-Packets-03.zip`; `seven/U36a7-Packets-04.zip`; `seven/U36a7-Packets-05.zip`; `seven/U36a7-Packets-06.zip`; `seven/U36a7-Packets-07.zip`; `seven/U36a7-Packets-08.zip`; `seven/U36a7-Packets-09.zip`; `seven/U36a7-Packets-10.zip`; `seven/U36a7.lrat.gz.001`; `seven/U36a7.lrat.gz.002`; `seven/U36a7.lrat.gz.003`; `seven/U36a7.lrat.gz.004` |
| U60a7 | pending U; historical modular proof stubs in Git, not OMA-admissible | not exclusively assigned in the audited TripleA claims | none located on the box or in Git | `seven/U60a7-Checked.zip`; `seven/U60a7-Input.zip`; `seven/U60a7-Packets-01.zip`; `seven/U60a7-Packets-02.zip`; `seven/U60a7.lrat.gz.001` |
| C7.H2.H2 | open | shared | H3 coverage accepted at receipt 0ea0568963cb; V36a33 whole donor accepted | donor groups U60a21 + ten U groups, and both tight triples, then parent joins |
| C7.H2.H2 H3 coverage | accepted | closed | receipt commit 0ea0568963cbf1876b9dda0bfa7f855c8338f69f; source sha256 6a233b06ce1367680f93dd2e7cb57f3aadc5815bd5cc8c44f1e85fa24bb44863 | — |
| C7.H2.H2 V36a33 | accepted whole-group donor | closed | receipt commit 9eaf3500b42250e6ffc8eaa2073ad75d13aa5498 | — |
| C7.H2.H2 U60a21 donor | statement byte-identical to sealed parent21; not accepted at this ID | reconciliation | sealed parent21; statement sha256 7a9d378f6a4529973da6d4805a1c18c90c2a2f40940c23238759c2fc217ed957 | identical-statement reconciliation or checked retarget |
| C7.H2.H2 TripleA [6,40,48] | statement byte-identical to C7.H1.H2 TripleA | depends on TripleA closure plus reconciliation | same as TripleA | TripleA root seal, then identical-statement reconciliation |
| C7.H2.H2 TripleB [0,3,63] | statement byte-identical to C7.H1.H2 TripleB | Kai TripleB plus reconciliation | TripleB child seals; local box LRAT backup | TripleB root seal, then identical-statement reconciliation |
| C7.H2.H2 ten U groups | same ten pending U groups; bucket statement byte-identical to v22 H3 of the group split | same as ten U groups | none located | the external archives listed per group |

Los nombres `seven/...` son entradas públicas de `manifests/available.sha256`. No están en Git, no están en esta caja y el release `q7-checkpoints-v1` no tiene assets.

## Respaldos de certificados

- Búsqueda: box workspace snake-in-the-box-q7, box workspace, /tmp, agent store, Git object names across fetched remotes, GitHub release q7-checkpoints-v1.
- Archivos de replay de los diez grupos U: **no encontrados**.
- src/seven/U*-Checked Lean stubs; every Part file is a run_cmd loader of external parts/NNN; parts payloads are not in Git.
- TripleA: respaldo local de certificado en la caja, 29672256 B, 174521 líneas LRAT, SHA-256 `c24f73e945eb697bab2ec5fee410ad426f36d84cbb3a6f49c788ff93a32f3ed0`. local box certificate backup; not required for the remaining H3.H1 receipts, which are already emitted and being checked by Kai.
- TripleB: respaldo local de certificado en la caja, 82391563 B, 433963 líneas LRAT, SHA-256 `0aec59cd74bdb9d2c73d27b1ebeac032bbe77368db7f232ed8c6af76bfc3aabe`. local box certificate backup; TripleB remains Kai-owned and was not rechecked.
- U60a21: local box certificate backup exists and was already used for the sealed U60a21 parent; contents not published.

## Ruta reproducible para cerrar C7 sin repetir búsquedas

1. Do not run any TripleA leaf. Wait for Kai to publish the 13 missing H3.H1 receipts and hf-H3H1-complete-parent.json on checkpoint/q7-triplea-free-receiver.
2. Then run the already published seal-H3-major.py and seal-TripleA-top.py against that receipt set. They assemble existing receipts only.
3. The TripleA root is already the H1 premise of accepted v22_R1_H2_R1. No new glue source is required.
4. For U60a21 inside vseven_delivery22 and inside C7.H2.H2: obtain maintainer-approved identical-statement reconciliation of the sealed parent21, or, if required, lint and check the source-only retarget prototype. Do not rerun 211/212/213/214.
5. For the ten U groups: supply the external archives named in manifests/available.sha256 (Checked/Input/Packets/LRAT). They are absent from Git, from this box, and from the GitHub release. After SHA verification, emit compact source-only group packages under the 524288 B limit. No new SAT search.
6. TripleB root is not sealed. Leave it to Kai. Its statement is byte-identical between C7.H1.H2 and C7.H2.H2.
7. C7.H2.H2: H3 coverage and V36a33 are accepted. Remaining are the same donor groups and the two tight triples, reusable by identical statement once proved on the C7.H1.H2 side, subject to the same reconciliation rule.

El manifiesto estructurado está en `C7_TRIPLEA_AND_U_AUDIT.json`.
