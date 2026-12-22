# Verify the two merged-parent Q₇ reductions

These files reproduce the two child inputs of local checkpoint `641694bfa042a4a97737a7704dba9a615ef13774`. Their SHA-256 checksums are unchanged. The two verification tools that changed since that checkpoint are pinned in oma-objects.txt alongside the other official inputs.

Use a new dedicated Linux work directory with the pinned Lean 4.33.1 release. Allow enough space for both the downloaded cache and the expanded Mathlib build. Each command must succeed before the next one starts.

```bash
set -euo pipefail
work="$HOME/q7-children"
bash check-children.sh probe "$work"
bash check-children.sh warm "$work"
bash check-children.sh check "$work"
```

The first step downloads the dependencies of Mathlib.Data.Nat.Basic. The second downloads the full pinned cache and requires Lake to confirm Mathlib readiness without building it. Only then does it build the shared formal-conjectures libraries and the SnakeInTheBox problem. The third checks readiness again and runs the unmodified OMA client and checker on each reduction. Logs and verdicts are kept in result.* directories. No submission, reservation or combinatorial search is part of this workflow.
