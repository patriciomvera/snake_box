# Direct proof checks

Use only the keys listed in cases.json. Each input is a complete proof attempt against one of the 43 derived targets. The pinned public parents are staged into an isolated checkout for each check. A successful checker verdict applies to those parent files. A filing must wait for their exact upstream merges.

For an independent replay use Bash, Python 3, Git and Linux Lean 4.33.1. From this folder run

    set -euo pipefail
    sha256sum --check SHA256SUMS
    work=$(mktemp -d)
    bash check-leaves.sh probe "$work"
    bash check-leaves.sh warm "$work"
    GROUP=c2_low bash check-leaves.sh check "$work"

The probe and full cache checks are required before checking the proof. The runner never submits a file or reserves a problem. Each matrix job uses a single listed key, so a later proof can be checked without repeating earlier passes.
