# Three crossings closed

The verified ledger covers 348 of 348 packet positions. The pending list
is empty. Complete348 applies C24Bank.of_pending0 to obtain
`C24Bank.total24_blocked : SnakeCross3Completion.LowerTotalBlocked 24`.
ThreeClosed applies Q7Extend.three_of_24 with this result to prove
`Q7Extend.three_crossings_impossible : ¬ SnakeAllCrossings.CaseWitness 3`.
The proof imports total 25 and uses the endpoint-restoration proof for
total 26. No historical total-26 bank is required.

Use Linux Lean 4.33.1 and the repository checkout. Put the archives in
dependencies.sha256 and Q7-C3-Extended26.tar.xz in a bank directory.
The Extended26 SHA-256 is
`31ab871ce3b867825401a3e0af580fdd40baf6e3ca9fd904ae0ee26cfd98bc96`.
The Kai donor handoff can instead be passed as a third argument.
From the repository root run

```bash
bash src/three/complete/verify.sh /path/to/bank import
```

This verifies hashes, extracts the predecessor layers in a new directory,
compares the shared public sources with the recovered files, checks the
Roll348 import, imports Extended26 and compiles both final assembly modules.
A fresh Lean process checks the exact types and prints the two axiom lists.
Both must match three-expected.txt. The earlier Roll archives are unnecessary.

Use `source` instead of `import` to rebuild the Roll348 and Extended26
layers using the verified predecessor banks. This takes substantially longer.
The recorded verification used the import mode. The graph bound and the
other crossing exclusions are outside this checkpoint.
