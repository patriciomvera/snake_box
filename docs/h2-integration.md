# Q₇ H₂ integration status

**Roll348.** The exact upstream inequality remains open.

| Component | Checked in this reconstruction | Remaining work |
| --- | --- | --- |
| Crossing 2 | The two-axis reduction in Axes and Join336 | Import Q7TwoCrossingsFinal and its dependencies, or exclude PairedTwo |
| Crossing 3, 26 edges | Q7Extend.total26_blocked via endpoint restoration | None |
| Crossing 3, 25 edges | SnakeQ7Assembly.crossing3_heavy25_blocked | None |
| Crossing 3, 24 edges | [348 of 348, no pending packets](../src/three/complete/) and C24Bank.total24_blocked | None |
| Crossings 0, 1 and 4–7 | Earlier audits are recorded separately | Import all matching modules with the final proof |
| H₂ | AfterThree checked H2_of_other_cases on the definition slice, with cases 2 and 4–7 as parameters | Compile the [official assembly](../src/assembly/) against the full pinned dependencies |

The assembled unconditional theorem is `Q7Extend.three_crossings_impossible : ¬ SnakeAllCrossings.CaseWitness 3`. It and `C24Bank.total24_blocked` import with only `propext`, `Classical.choice`, and `Quot.sound`.

## Historical checkpoint

The following earlier inventory describes a separate recovery. Its packet
counts and module names are retained for provenance.

**2026-12-17 (Chile).** The exact upstream goal `LongestSnakeInTheBox 7 ≤ 50` is not yet assembled. The current blocker is restoring the dependencies of the three-crossing exclusion, not an open search across all crossings.

| Component | Checked result | Remaining work |
| --- | --- | --- |
| Crossing 2 | `two_crossings_impossible` imported in Lean 4.33.1 after fresh extraction of the recovered cache. | The checked cache is not publicly hosted. Verify its import alongside the other cases. |
| Crossing 3, 26 edges | All 367 replay modules sealed. `SnakeQ7Recovery.heavy26_excluded` passed its axiom audit. | Confirm a portable copy of the compiled proof or reconstruct it from the pinned sources. |
| Crossing 3, 25 edges | Reversal and ranked reductions checked; one 13+12 branch is empty and another is covered by twelve masks. | Recover complete heavy coverage and shared light certificates for `crossing3_heavy25_blocked`. |
| Crossing 3, 24 edges | Ranked reductions and a 19+5 exclusion for mask `9683467679614196289` at ordered ports `[0,44,54]` checked. | Restore the remaining ranked certificate banks for `crossing3_heavy24_blocked`. |
| Crossings 0, 1 and 4–7 | Case exclusions were checked in prior runs. | Verify their compatibility in the final import tree. |

The recovered `Cross3Complete.lean` source has recorded SHA-256 `7ce6b4d731599ab5f3a2988cb76cc55b090fbd1d9ddc831ca9142167e7ae85af`. Its closing declaration is:

```lean
theorem crossing3_impossible : ¬ SnakeAllCrossings.CaseWitness 3 :=
  SnakeCross3Completion.case3_from_archived_heavy26
    crossing3_heavy24_blocked crossing3_heavy25_blocked
```

This excerpt records the historical assembly; it does not replace its imports. The successful fresh audits above reported only `propext`, `Classical.choice`, and `Quot.sound`. Completion requires a fresh import and axiom audit of the unconditional upstream H₂ theorem, with no admitted steps. This note is not a proof bundle or an upstream submission.
