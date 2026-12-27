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

The two normalized C5 sets are {0,12,48,60,21} and {0,12,48,60,31}. The private proofs for these cases use a declaration mechanism blocked by the public checker. The associated combined-group certificate files have the following identities.

| Group | Bytes | SHA-256 |
| --- | ---: | --- |
| P1221 | 13114799 | 58dcfc4937b487f69c7818ef3dcc98ceb32a494bda59d1acb13171dc95a22143 |
| P1231 | 16363643 | 35018c6df6958b5b293dc9b67dcc64f22de2b75a768c6f46b14f5e42939836ec |

These files are far larger than the normal 512 KiB proof allowance and are not included. Their size does not imply a lower bound on an individual proof. No SAT search or path generation was used.

## Reusing proofs for the two fourth-port lists

Run `bash redirect.sh` with the same toolchain. [Redirect.lean](Redirect.lean) imports the exact parent definitions from the derived ledger and the fork lemmas above. Both [audits](Redirect.log) list only propext, Classical.choice and Quot.sound.

| Parent | Checked implication | Source proof to prioritize |
|---|---|---|
| C5.H2 | `reuse5 : H1 → H2` | C5.H2.H1 |
| C6.H2 | `reuse6 : H1 → H2` | C6.H2.H1 |

Each implication eliminates a separate certificate task once the first proof is available. The second public ID still requires its own complete submission. Neither implication assumes that a sibling proof can be imported by the checker. The proof body can be reused when preparing the second source file. No public subgoal or reduction has been added.

At five crossings the existing exclusions leave only the fourth corner 60. The checked isometry for the square sends an extra port to 21 or 31. For 31, XOR by 12 and interchange the two high coordinate pairs to get 7 while permuting the four corners. Both 7 and 21 belong to the first list.

At six crossings the same argument applies whenever 60 is present. Otherwise the three extra ports must lie outside {0,12,48}. The neighborhood capacities, forbidden triangles and nonadjacency leave only weight-three and weight-five words. Every allowed weight-three word can be sent to 7 or 21 while preserving the fork. Three distinct weight-five words share the neighbor 63 and would form a forbidden triangle. Every transport preserves the exact side sequence, the injectivity and induced adjacency conditions, and the no-triangle premise.

## Source-size check on the existing C5 traces

Restricting the archived traces to literals 61, 125 and 341 and propagating the forced units allows a backward pass through the recorded hints. This is an encoding measurement, not a Lean exclusion. Even after omitting the clause literals and gzip-compressing the renumbered hint differences, the two streams measured 5,439,198 and 6,977,221 bytes. Neither can fit in a 524,288-byte public source file in that encoding. These numbers describe that encoding only. The private traces and logs remain outside Git.

## Triangle branch

Triple.lean imports ForkEvidence. For any fourth port in {3, 15, 27, 39} the three ports 40, 48 and the fourth have the same parity. Their neighborhoods contain 16 distinct columns. At most six can be occupied, but at most nine can be empty. The exact shape and adjacency assumptions for five and six crossings imply the contradiction via wideTriple. This leaves {24, 31} in C5.H1.H2 and {24, 31, 35} in C6.H1.H2. Neither public statement has been discharged. Run bash triple.sh to check the two cuts.

## Seven-flip axes

Axis.lean checks the slice along any coordinate and equates the public profile count to its number of crossing columns. For either endpoint profile, profile7 gives exactly nine even holes and ten odd holes on each seven-flip axis. Every set of m odd ports has at most 2m + 9 distinct neighbors. This applies to both open C7 leaves. A contradiction for all the remaining port configurations is still needed.
