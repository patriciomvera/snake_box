# Seven Q7 reductions below PR 335136

These are conditional source reductions. The pinned OMA tree contains the exact two proposed parents. Verification on that tree does not establish a merge. Confirm that both parents landed byte for byte on upstream main and check for conflicts before submission. Only accepted files under reductions/ may be considered for the batch.

Use Ubuntu Linux, Lean 4.33.1, Python, Git, curl and a clean work directory with space for the formal-conjectures cache. The checker and its dependency inputs are pinned in oma-objects.txt. A missing Mathlib cache is a stop condition.

    set -euo pipefail
    sha256sum -c SHA256SUMS
    sha256sum -c reductions.sha256
    work=$(mktemp -d)
    bash check-seven.sh probe "$work"
    bash check-seven.sh warm "$work"
    GROUP=c2 bash check-seven.sh check "$work"

Use c2, c3, c4, pair, c5, c6 or c7 to check a single target. The groups low and high use separate runners. Each target has a fresh OMA checkout, report, axiom audit, run log and checksum file. Checks on one runner reuse its pinned formal-conjectures build sequentially. Results are in result.*/<target>/, and a completed check has a checked.sha256 file. There are no private imports, resumes of combinatorial searches or automated submissions in the workflow.
