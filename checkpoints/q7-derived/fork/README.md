# C5 and C6 triangle-free fork evidence

These are standalone Lean consequences. C5.H2.H2 and C6.H2.H2 remain open in the public ledger. This folder contains no submission or new OMA reduction.

Use Linux Lean 4.33.1 and run

```sh
(cd .. && sha256sum --quiet -c SHA256SUMS)
bash check.sh
```

Only the Lean distribution is required. The reference statements H2-C5.txt and H2-C6.txt give C5.H2.H2 and C6.H2.H2 from the [derived ledger](../obligations.json). The parent IDs appear above the corresponding theorems in ForkEvidence.lean. The final audit log records the three allowed axioms for every named result.

| Fourth port after 0,12,48 | C5 | C6 |
| --- | --- | --- |
| 3, 15, 23, 29, 63 | exclude5 | exclude6 |
| 60 | square5 | square6 |
| 31, 61 | outside this H2 | open |

The five direct exclusions use an upper bound of nine odd holes and two incident projected edges per double. At least 18 distinct neighboring columns violate that combined bound.

Theorems square5 and square6 only establish geometry. When 60 is present, every additional port lies among the sixteen entries of Wedge.outer. Each is isolated from the four initial ports. The proof uses the no-triangle hypothesis and a five-port incidence bound. An isometry preserving the exact side sequence and all path constraints maps a chosen additional port to 21 or 31 and permutes the four initial ports. In C6 the other additional port stays unconstrained. The separate Wedge.Sheet.saturation theorem requires at least six occupied exclusive odd neighbors, at most one occupied shared odd neighbor, and at least fifteen occupied far odd columns. When 24 projected odd columns are occupied the counts are exactly 8, 0, 16.

The immediate C5 gap is a standalone refutation for each of the port sets {0,12,48,60,21} and {0,12,48,60,31}. The private proofs for these cases use a declaration mechanism blocked by the public checker. The associated combined-group certificate files have the following identities.

| Group | Bytes | SHA-256 |
| --- | ---: | --- |
| P1221 | 13114799 | 58dcfc4937b487f69c7818ef3dcc98ceb32a494bda59d1acb13171dc95a22143 |
| P1231 | 16363643 | 35018c6df6958b5b293dc9b67dcc64f22de2b75a768c6f46b14f5e42939836ec |

These files are far larger than the normal 512 KiB proof allowance and are not included. Their size does not imply a lower bound on an individual proof. No SAT search or path generation was used.
