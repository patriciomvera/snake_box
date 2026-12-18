# Donors and conditional assembly after Roll318

The 29 entries marked pending in the [Roll318 donor ledger](../frontier/donors.tsv)
are now proved together by `C24Bank.lastDonors`. Its type is a bank indexed by
the exact mask list. This fills the donor list used to schedule proofs. It
does not establish packet coverage or exclude a packet by itself.

`C24Bank.three_of_remaining` combines Roll318 with the existing total-25 proof.
It still requires the 30 indexed packet proofs from that snapshot and three
total-26 premises (`Partition26`, `SingletonBlocked`, `BalancedBlocked`).
No H₂ proof is claimed.

To check both results from the repository root, add the file pinned in
[dependency.sha256](dependency.sha256) to the [Roll318 bank](../frontier/README.md).
Then run

```bash
CHECK_AFTER318=1 bash src/three/frontier/verify.sh /path/to/private-bank
```

This checks the saved donor objects and their source matches, compiles
the short conditional assembly and checks both axiom reports.
With `source` as the second argument the longer verification rebuilds
all listed modules for both layers against the pinned earlier dependencies.
