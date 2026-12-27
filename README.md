# Snake-in-the-Box in Q₇

**Lean 4.33.1 verified the unconditional bound locally. Official Left to Solve acceptance remains open.**

The checked application has no crossing, minimum-axis or other hypotheses. It uses the four definitions and the exact H₂ declaration from the pinned upstream sources in a local module. See [the application](checkpoints/h2-6687/r2/high/closure/root/Bound.lean), [the downstream theorem](checkpoints/h2-6687/r2/high/closure/root/AuditBound.lean) and [the recorded axiom audit](checkpoints/h2-6687/r2/high/closure/evidence/checked-AuditBound.log).

```text
checkedBound : SnakeInBox.LongestSnakeInTheBox 7 ≤ 50
'checkedBound' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The proof combines the lower minimum classes with two checked derivations of the higher minimum result. One applies six geometric lemmas, the other uses the three minima directly. The [integration record](checkpoints/h2-6687/r2/high/closure/STATUS.md) tracks each input. The [fresh Linux replay](checkpoints/h2-6687/r2/high/closure/evidence/clean-H2.log) used compiled interfaces from previously checked proof banks.

## Verification options

* Check Git files and recorded evidence with `python3 -B checkpoints/h2-local/verify.py`. This runs no Lean jobs.
* Check the source-only minimum split and geometric reductions with `bash checkpoints/h2-6687/r2/high/check.sh` on the pinned Linux toolchain. This checks only the reduction layer.
* Recheck the full local theorem with the [private input inventory](checkpoints/h2-local/) and [replay commands](checkpoints/h2-6687/r2/high/closure/README.md). A clone alone lacks the compiled interfaces, Mathlib bundle and original proof banks.

The public checker requires the full pinned project and accepted source dependencies. Its import rules exclude the private interfaces used for local integration. The recorded local result is independent of a future official verdict. No submission is part of this checkpoint.

## Historical crossing proofs

The following table describes the individual proofs and their earlier checkpoints. The integration record above supersedes older progress notes. Source directories use separate paths where the historical proofs reused module names.

| Crossings | Result | Evidence available here |
|---|---|---|
| 0, 1 | `CertifiedCrossings.zero`, `CertifiedCrossings.one` | Higher-base sources and a fresh import audit |
| 2 | `two_crossings_impossible` | Linux cache restored and audited jointly with crossing 3. See src/assembly/README.md. |
| 3 | `Q7Extend.three_crossings_impossible` | [348 of 348 total-24 packets and final audit](src/three/complete/), with total 25 and [total 26](src/three/extended/) |
| 4 | `Census.four_crossings_impossible` | Four-case assembly, donor archives and recorded audit |
| 5 | `Higher.five_crossings_impossible` | FinalFive, certificate inputs and recorded audit |
| 6 | `Higher.six_crossings_impossible` | FinishSix, donor and group checkpoints, recorded import |
| 7 | `Higher.seven_crossings_impossible` | FinalSeven, all 12 groups, 164 retained pairs and a recorded fresh import |

The case proofs use Lean to connect the physical witness to finite constraints.
Checked transfers can cover several port sets. Solver results require a checked
refutation and a witness-to-formula proof. The audit target is the axiom list
`[propext, Classical.choice, Quot.sound]`.

## Inputs and attribution

Use Linux x86-64 Lean 4.33.1, build 819816b2e0a3bf405af45ae5c7af2491d8f5bee6,
including lean and leantar. See UPSTREAM.lock for the formal-conjectures
target, Mathlib and the Left to Solve reduction revisions. The reduction
namespace in that lock is distinct from the project label
`SnakeInBox.snake_small_dimensions.R1.H2`. Upstream integration remains to be checked.

The project sources are from Patricio's Q7 checkpoints. Preserve embedded
attributions and upstream terms. No new license is granted in this snapshot.
The toolchain and upstream repositories are separate dependencies.

## Restore historical crossing inputs

No public release is attached yet. Large inputs are kept outside Git.
The manifests identify the exact local candidates. The four copies of the
higher-level base ZIP slices in each relevant set must keep their original names.
The final seven-case manifest has 108 entries and SHA-256
`f2b05372cd20369cbca67f7434a7d93b75feec0098a80dcff5ac012c92372ce0`.

With Python 3.11+, Bash, GNU coreutils, unzip, gzip and xz installed, work from
the repository root. Download all the files named in manifests/chunks.sha256
to one flat directory called chunks when those assets are available. Use a
new directory for each restore.

```bash
set -euo pipefail
python3 tools/release.py restore chunks assets
python3 tools/release.py check assets
A="$PWD/assets"
cat "$A"/seven/Higher-base.zip.00{1..4} > "$A/Higher-base.zip"
echo "5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1  $A/Higher-base.zip" | sha256sum -c -
unzip -q "$A/Higher-base.zip" -d foundation
(cd foundation && sha256sum --quiet -c BASE.sha256)
LEAN_PATH="$PWD/foundation/objects" lean tools/Audit01.lean
```

* For 4, read tools/four/README.md. Start with the prior ordered donors and
  the coverage and ledger archives in assets/four. Build the budget-22/24
  objects from Q7-budgets-22-24.zip before the three Q7-four ZIPs. That replay
  requires matching compiled predecessors. A clean complete replay of this
  dependency chain has not been tested for this snapshot.
* For 5, run `mkdir replay5 && (cd replay5 && bash "$A/five/restore-pinned.sh" "$A/five")`.
  Allow substantial disk space for uncompressed modules. Use the full FinalFive
  script. The older four-root example in the archived README is partial.
* For 6, unpack SixFinish.zip into a fresh copy of assets/six containing
  the files from SIX-SHA256SUMS. Verify that manifest and run
  `bash restore-final.sh "$A/Higher-base.zip"` there. Follow tools/six/README.md
  using assets/six-forty for the five remaining input archives and SixFortySources.
* For 7, run `python3 tools/seven/restore.py "$A/seven" restored-seven`, then
  `(cd restored-seven/resume/next/Seven && bash native-import.sh)`.
  See tools/seven/RESTORE.md. Use 40 GiB free disk for native expansion.

The source tree is a reading copy. Large generated clauses and records may
live only in the asset sets. Some generator scripts expect the historical build
tree. Restore scripts and checked inputs are the preferred verification path.
The snapshot packaging test verified chunk round trips and the base import.
The Linux crossing-2 audit and joint assembly log are in audits/two-linux.log and audits/after-two-three.log.
