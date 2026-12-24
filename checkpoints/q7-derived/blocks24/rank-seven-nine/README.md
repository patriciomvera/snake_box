# H3 ranks 7-9

[Actions diagnostics](https://github.com/patriciomvera/snake_box/actions/runs/51496180267) on d084b65bda90bd2785756f36ce37b962806097a1. Run the pinned measureH3.py workflow with each matrix group separately. This instruments isolated declarations of the previous representative 9993b221fffb5251d37d225c7704218d60a9ab7c993178cdab8d8ba4196f5861. A sample records elapsed deciseconds, current cgroup MiB, maximum sampled MiB since the previous line, anonymous MiB, cumulative peak MiB and audited names. The first pulse follows selected. Each slice pays its own startup.

| Lane | Declared rows or donors | Elapsed s | Peak MiB |
| --- | --- | --- | --- |
| [rows0](rows0.txt) | 87 | 230.4 | 4998 |
| [rows1](rows1.txt) | 87 | 191.5 | 3806 |
| [rows2](rows2.txt) | 87 | 290.7 | 4110 |
| [rows3](rows3.txt) | 87 | 256.7 | 4850 |
| [bank](bank.txt) | 154 | 608.3 | 4980 |

The four row runs total 969.3 seconds, including repeated startup and profiling. They partition the original 348 rows by index modulo four. The new standalone source uses the same rows and kernel checks in synchronous groups with balanced append proofs. For the donors it uses QuickDonor.convertOK, the packed-neighbor equivalence from the H4 proof. The previous bank measurement is a comparator and is not part of the new estimated cost.

Local Lean 4.33.1 timings, one thread and stack 65536. In a fresh folder with the rank diagnostic Test32 and BandD on LEAN_PATH, compile Quick3, Bank3Only and TimingH33 in that order. Bank3Only uses the actual packed donor terms. TimingH33 is conditional on coverage and donor success and checks the remaining application including affine transfers. These component results give no ledger credit.

* Quick3 took 6.974 seconds with 2299656 KiB max RSS.
* Bank3Only took 305.865 seconds with 3186860 KiB max RSS.
* TimingH33 took 39.382 seconds with 3069188 KiB max RSS.
