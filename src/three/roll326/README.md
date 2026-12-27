# Total 24, packet checkpoint 326

Lean checks coverage of 326 out of 348 packet positions. The 22 remaining
positions at this checkpoint are listed in pending.txt and all have their
donors. The donor ledger contains 1,291 entries. Donor availability and
partial scans do not discharge a packet.

The audit checks `C24Bank.covered326`, `C24Bank.lengths326`, and
`C24Bank.of_pending22`. The last theorem requires a proof of
`C24.PacketClosed (C24.snapshotNode i) 0` for each pending index.

Use Linux Lean 4.33.1 with the private archives in dependencies.sha256.
The source manifest reuses unchanged modules from roll281, frontier and
after318. From the repository root, run

```bash
bash src/three/roll326/verify.sh /path/to/bank import /path/to/Q7-C3-Kai-donor-handoff.zip
```

Pass `source` in place of `import` to compile this layer in dependency order.
The source mode still requires the predecessor banks.

## Conditional two-axis reduction

Set `EXTENDED26` to the absolute directory extracted from
`Q7-C3-Extended26.tar.xz` (SHA-256
`31ab871ce3b867825401a3e0af580fdd40baf6e3ca9fd904ae0ee26cfd98bc96`)
to compile Axes and Join326 at the end of the same command.

The two global endpoints differ in at least two coordinates, since they
are distinct and nonadjacent. Each such coordinate flips an odd number
of times. If a single axis flips twice and all other axes flip at least
eight times, the walk has at least 2 + 9 + 9 + 4 × 8 = 52 edges, a
contradiction. Once cases 3–7 are excluded, a second axis must flip
twice. This reduces the missing case-2 proof to excluding `Q7Axes.PairedTwo`.

`Q7Axes.reduction` still takes the 22 packet proofs, the paired-axis
exclusion, and cases 4–7 as hypotheses. It makes no upstream H₂ claim.
