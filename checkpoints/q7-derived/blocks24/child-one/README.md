# C3 first-child measurements

Only c3_block2_1 and c3_block4_1 are in scope. The reference commit is 44dbc1f86537f01c244f1ca09dda00cdd09d480b. Run identifiers link to GitHub Actions. Diagnostic passes do not change the fixed ledger.

## Isolated runs

Run [51483254036](https://github.com/patriciomvera/snake_box/actions/runs/51483254036) uses the reference file bytes and the script at 11d1a48a5da9450e0f14b56440bd0d39b81076e8. The test extracts the declarations after the parent import and before the final join, imports Mathlib, and isolates rows or donors with their common definitions. Each pulse follows a declaration audit. Sampling and synchronization change scheduling. The numbers locate expensive intervals and do not identify the exact last declaration of a prior killed process. SAMPLE columns are elapsed deciseconds, current cgroup MiB, maximum sampled MiB since the previous line, anonymous MiB, running cgroup peak MiB and names completed. Multiple names are a single interval. The BEGIN and END of a diagnostic are not official verdicts.

* [H2 bank](https://github.com/patriciomvera/snake_box/actions/runs/51483254036/job/159100763603) 124.0 s, 2210 MiB peak. [Samples](2_bank.txt)
* [H2 rows](https://github.com/patriciomvera/snake_box/actions/runs/51483254036/job/159100763653) 214.0 s, 2809 MiB peak. [Samples](2_rows.txt)
* [H4 bank](https://github.com/patriciomvera/snake_box/actions/runs/51483254036/job/159100763479) 270.7 s, 2995 MiB peak. [Samples](4_bank.txt)

## Local Lean 4.33.1 controls

Compile with lean -j1 -s65536 in the same Mathlib environment with the parent, ../band-profile and ../routing-checks on LEAN_PATH. Use Region for SyncSample and SyncRemaining, Windows2 for SyncProbe, and NewFullJoin and FullJoin4 for the corresponding CheckTerms and CheckTree tests. Their dependency instructions are in the existing folders.

On the same 81 H2 rows, the original Remaining20 took 199.889 s with peak RSS 6911208 KiB. SyncRemaining took 195.898 s and 3186052 KiB. Theorem groups use Lean's synchronous elaboration of mutual blocks. The proof obligations remain ordinary kernel-checked theorems. The other 16 rows are in SyncSample. SyncProbe is the H4 e172 control.

CheckTerms and CheckTree test assembly assuming each individual result. The first version combines the proofs as a balanced tree against flat data. Both tests timed out at 80 s. Matching the data and proof trees (CheckTree) checked in 5.931 s and 6.600 s respectively. Both conditional assemblies use only propext. Full candidates include all the individual proofs without these diagnostic assumptions. The pinned checker, memory cap and time limit are unchanged.
* [H4 rows](https://github.com/patriciomvera/snake_box/actions/runs/51483254036/job/159100763139) 970.9 s, 4922 MiB peak. [Samples](4_rows.txt)

The H4 row peak sample ended at coverAt58. The isolated row and donor checks plus earlier join timings justified testing grouped proofs at the original 12 GiB cap. The changed children reuse the exact certificates and use balanced conjunctions over matching list append trees. The parent and siblings remain unchanged.
