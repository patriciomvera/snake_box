# Q7 minimum-axis proof integration

The pinned Lean version is 4.33.1 on Linux. The R2 declaration matches Git blob 62b2449cfdae13a164b4ca4815c8403d1dc67cb0. The archived reduction came from PR 326128 at b09378625f658f3d53d54a525751954c09d788f9. Official acceptance is separate.

| Piece | Local check | Evidence |
|---|---|---|
| 2–4 | The separate Three and Four adapters and their composition checked. | checked-LowerCheck.log, ApiThree.log and ApiFour.log |
| Five | 16/16 exact port group inputs. Both required leaves and full minimum checked. | See Batch audit logs and the corresponding Api and Audit reports. |
| Seven | 12/12 exact port group inputs. Both required leaves and full minimum checked. | See Batch audit logs and the corresponding Api and Audit reports. |
| Six | Triangle and fork leaves, full minimum and stock consumer passed | Six-producer.txt and Six-import.log |
| High R2.H2 | Checked via highWithForks and also directly via the minima. | HighClosed.log and AuditUpper.log |
| R1.H2 | Unconditional local bound checked on the definition slice. | checked-ParentCheck.log, checked-Bound.log and checked-AuditBound.log |
| Official | Six reductions and four source proofs passed staged lint. No official verdict on H₂. | The local proof uses private compiled imports. No public submission was made. |

## Replay

Run bash replay.sh /absolute/BoardMath.tar.zst in the consumer ZIP. Use bash verify.sh --high-only for the 5–7 check without Mathlib. Reproduction of the private producer checks requires the companion producer kit and pinned original objects. See README.md in each package. Git contains proof sources, evidence and hashes, not the original private bank.

The historical exclusions were checked individually. The new proof uses typed applications of matching objects. The producer uses Lean importModulesCore, finalizeImport at trust level zero, processCommands and writeModule. The optional storage backend operates on temporary verified mappings and checks the restored data. Its program is absent from the stock consumer. The private proof bodies are retained. The fresh six consumer opened 27 local files from nine modules plus toolchain files. The three six-interface facets total 31,912 bytes. The early combined seven import reached its time guard without a proof. All credits for seven come from the split jobs.

The checker entry point is tools/check.sh in open-math-agents. It has not accepted the private proof banks. The pinned R2 proposal was unmerged at the last inspection.

The earlier aggregate object and the C3 bank both use the name LowClosed. The final application imports the C3 bank through an isolated path and combines throughThreeApplication with noFour. Only this split route is used by the replay.

## Fresh Linux verification

The full archive assembled from f701a4a04d7af39809513eeff21b4849b71f4edf passed in 49.605 seconds with Lean 4.33.1. This time covers the clean consumer and extraction of the selected external Mathlib objects. The original producer imports are separate. See evidence/clean-H2.log. The checksums in evidence/Q7-H2-SHA256SUMS cover the original downloads, including the unabridged log. The local goals are

    upperMinimum : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2
    verifiedH2 : OMA.R_SnakeInBox_snake_small_dimensions_R1.H2
    checkedBound : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50
    'checkedBound' depends on axioms: [propext, Classical.choice, Quot.sound]

For official checking, the first import must be the target module. Only Mathlib imports may follow it under the pinned tools/lint.py. The private Lean modules in the consumer cannot serve as submission imports. The six staged reductions and four source proofs have lint results in ../evidence/preflight.txt. The remaining bank-backed leaves and the lower branch need checker-compatible public source dependencies. A separate attempted check of the parent reduction reported an infrastructure fault cloning Mathlib before it could check that reduction. No official H₂ verdict or submission is recorded here.
