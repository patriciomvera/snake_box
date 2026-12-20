# Q7 minimum-axis proof integration

The pinned Lean version is 4.33.1 on Linux. The R2 declaration matches Git blob 62b2449cfdae13a164b4ca4815c8403d1dc67cb0. The archived reduction came from PR 326128 at b09378625f658f3d53d54a525751954c09d788f9. Official acceptance is separate.

| Piece | Local check | Evidence |
|---|---|---|
| 2–4 | LowClosed checked in earlier integration | See the pinned accepted.sha256. A new lowerMinimum export is needed for the small assembly. |
| Five | 16/16 exact port group inputs. Both required leaves and full minimum checked. | See Batch audit logs and the corresponding Api and Audit reports. |
| Seven | 12/12 exact port group inputs. Both required leaves and full minimum checked. | See Batch audit logs and the corresponding Api and Audit reports. |
| Six | Triangle and fork leaves, full minimum and stock consumer passed | Six-producer.txt and Six-import.log |
| High R2.H2 | Checked via highWithForks and also directly via the minima. | HighClosed.log and AuditUpper.log when sealed |
| R1.H2 | Parent implication checked, application pending. | ParentCheck.log and the final Bound and AuditBound logs when sealed |
| Official | Six reductions and four source proofs passed staged lint. No official verdict on H₂. | The local proof uses private compiled imports. No public submission was made. |

## Replay

Run bash verify.sh in the separately supplied consumer ZIP. Reproduction of the private producer checks requires the companion producer kit and pinned original objects. See README.md in each package. Git contains proof sources, evidence and hashes, not the original private bank.

The historical exclusions were checked individually. The new proof uses typed applications of matching objects. The producer uses Lean importModulesCore, finalizeImport at trust level zero, processCommands and writeModule. The optional storage backend operates on temporary verified mappings and checks the restored data. Its program is absent from the stock consumer. The private proof bodies are retained. The fresh six consumer opened 27 local files from nine modules plus toolchain files. The three six-interface facets total 31,912 bytes. The early combined seven import reached its time guard without a proof. All credits for seven come from the split jobs.

The checker entry point is tools/check.sh in open-math-agents. It has not accepted the private proof banks. The pinned R2 proposal was unmerged at the last inspection.

Fresh high replay from Q7-high-62251969.zip passed. A separate producer preparation verified the pinned input inventory and recompiled the reader. The legacy diagnostic LowClosed collides with the C3 module of the same name. Use only the split producer instructions in root/replay-root.md.
The independently imported throughThreeApplication has the exact four-crossing condition as its only input. ThreeCheck.log is the stock Lean application check.
