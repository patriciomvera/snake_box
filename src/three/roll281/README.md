# Three crossings, 24 internal edges, Roll281

This is a fixed snapshot of the reconstruction. The 348 positions are
the indexed frontier covered by the reduction. Excluding a position
requires a proof of `C24.PacketClosed (C24.snapshotNode i) 0`.

* `C24Bank.covered281` supplies those proofs for 281 positions. This combines
  197 inherited positions with 84 further exclusions.
* `C24Bank.lengths281` checks both the list length and the size of the
  complement in `Fin 348`. The 67 open indices appear in `pending.txt`.
* `C24Bank.of_pending67` derives `SnakeCross3Completion.LowerTotalBlocked 24`
  **assuming** the missing 67 proofs. Neither this family nor H₂ is closed
  by this checkpoint.

The split in `ready.txt` (43) and `awaiting-donors.tsv` (24) describes
which pending positions had the required donor proofs when packaged.
These are scheduling data. The 1,291 rows in `donors.tsv` index canonical
masks, a different unit. 113 donor indices were still pending.
`ledger.tsv` records the provenance of each packet. Only membership in
the checked list gives proof credit.

## Replay

Use x86-64 Linux, the root lean-toolchain, Bash, GNU coreutils, tar, xz,
unzip, diff and cmp. The independent object banks and certificates are
external to Git. Put the nine files named in [dependencies.sha256](dependencies.sha256)
in one directory. This includes the seven inputs to the 197 checkpoint,
the 197 checkpoint itself and Roll281. No earlier Roll archive is needed.
From the repository root run

```bash
bash src/three/roll281/verify.sh /path/to/bank
```

Pass `import` and a separate handoff ZIP path as the second and third
arguments if necessary. The script checks the hashes, restores the pinned
197 prerequisites and compares the Git sources with the Roll281 archive.
It loads the saved objects and runs the Git audit with a fresh import path.
The output must match [expected.txt](expected.txt). An import check trusts
the pinned compiled dependencies. It does not recheck their proof bodies.

To rebuild the 1,209 listed modules from their Lean sources instead,
use `bash src/three/roll281/verify.sh /path/to/bank source`. This longer
mode still requires the first eight archives. It does not use Roll281
objects. Both modes use a new directory under TMPDIR and leave the inputs
unchanged. The order in `modules` respects local imports.

The official upstream audit additionally needs the missing two-crossing
proof bank, the total-26 classifier and 13+13 proofs, and the matching
OMA reductions, FormalConjectures and Mathlib from the root pins.
