# C4 even geometry 000356

Lean 4.33.1 verified the unconditional theorem `Q7Direct.G000356.geometry` and the 17 registered descendant statements in [targets.json](targets.json). The geometry corresponds to `even4_delivery424222`, the H2 statement in `even4_delivery42422`. The geometry source and all 17 adapter theorem sources are unchanged from the v2 input.

This independent modular verification covers one geometry. C4.H2.H1 as a whole still requires the other dependencies and official acceptance. No upstream client verdict is claimed.

## Verification

* The v2 source package weighed 3,773,936 bytes. Its SHA-256 was `c2308f3d8729491cba3fc3a7ee75ecb5c42f7b1669eeb74f5f02cac412b3da95`. Every internal file was verified before extraction.
* The original kernel checks exceeded 2,400 MiB on B00002 and B00003. Sequential composition splits the larger checks into shorter runs. A00163 and A00272 required separate proofs for ordered route segments and smaller imports for mapping equalities. A direct comparison with v2 verified the exact 42,056 additions, 759,709 hints, input and output words, route lists, and soundness theorem bodies. No new search or change to RupReplay5 was used.
* The private runner SHA-256 was `121fea488c3970b437cdfb79263ef43ea32bd8384886682340b57077c63c4377`. The runner checked Mathlib package pins and used the warm FormalConjectures checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Lean was `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` on Linux x86-64.
* A single worker checked 1,133 dependencies with a 2,400 MiB limit. The final import failed with a memory exception. With those verified receipts retained, the last three modules and final audits completed at 3,600 MiB. Every local dependency hash was reconciled against [receipts.tsv](receipts.tsv). The unused RupList5 file is included in [the source manifest](sources.sha256) and outside the proof's transitive imports.
* [Axiom output](axioms.log) for the refutation, geometry and 17 adapters contains only propext, Classical.choice and Quot.sound. [Statement guard output](guard.log) records all 18 successes in the order given in targets.json. The unmodified guard from OMA `26b4f6bc54ca49aa93a9f51111849daac01d9519` ran against a separate import containing exact definitions extracted from the hash-checked registered parent sources. This audit did not build the complete upstream Mathlib ancestry.

## SHA-256

| Artifact | Digest |
| --- | --- |
| Geometry source | `c3b51beb0b2a1437eac61b07788d4e2612585332f3d81942fb9d2e8007f18ab5` |
| Adapter source | `0ae5e366f07c4938ea2ea7ef1303a18991b18668b5f19a992bf1e17176694994` |
| Geometry proposition | `110725d22835f7a43bb9fcf9fdccdd1dbe31744fb87bdea657e07e49cd247ffc` |
| Source manifest | `efbb4d8e5d4242df025dc81858af8d5fa3dccb2a21fadb4dfe2de36baabe9408` |
| Receipt table | `26bd0230dd9df2dfdbb135bf479d4d0fc91b4cc17b2c48a8ec01e41133a44946` |
| Independent statement module | `587de610394a8e605f93a3d20d5de7384aa319c4ec185d1730b4b92112f16193` |
| Guard invocation module | `f4dbca663869fbbc524e50af20ed0604387758bcfd3039b9abdb57d462a1cf96` |
| OMA guard source | `026b6e1bdd86b2653ee7ab580fd74037478e3eadae20ccc4942900ce3b9e2d8f` |
| Axiom output | `49c7a45ef7a06d36a7c138046388b972b9cc7d51fd5752e96bac1ff9051d0996` |
| Guard output | `b6a82b86382c0283879108338e52613d566a7be28f8e4b622f0eeb79e3b1e02c` |
| Private source archive | `9c8a851e799ea5be58ab2c3ee532a58ac8f6583e76c6c50f97a0d7fb4ce8c32d` |

Private proof data, object caches and archives are excluded from this checkpoint.
