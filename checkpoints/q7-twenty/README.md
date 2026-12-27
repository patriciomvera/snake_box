# Q7 public leaf checks from 30c05d2

This is a staging area. Its parents come from the exact proposed files in PR 335136 and the seven reductions at 30c05d263aeac19423177c0c8b37696f1847a625. The runner copies only the required ancestors into each isolated checkout. It calls the unchanged checker on the candidate file. A passing check establishes the step or reduction relative to those parents. Filing requires each prerequisite to have merged unchanged.

Use Linux, Bash, Git, Python 3, curl and Lean 4.33.1. In a clean directory with room for the full formal-conjectures cache run these commands from this package.

    set -euo pipefail
    sha256sum --check SHA256SUMS
    work=$(mktemp -d)
    bash check-leaves.sh probe "$work"
    bash check-leaves.sh warm "$work"
    GROUP=c4_three bash check-leaves.sh check "$work"

Use a key from cases.json to check another single file or use four, profiles, lower or wedge for the four groups. Results and witnesses of the exact inputs appear under result.*/<key>/. The public verdict marker is the gzipped JSON from the official client, encoded in base64. The pinned official checker, toolchain, Mathlib and formal-conjectures readiness gates match the prior checkpoint. No filing, lease or combinatorial search occurs.

## Local diagnostics

The local guard replaces the import header with Lean and the exact direct parent hypotheses. It checks the unchanged candidate body, target, subgoal list and axiom report in its own module. This is a smaller import environment than the official checker. Use a new output directory and the official guard pinned by oma-objects.txt.

    python3 guard.py /path/to/tools/oma_guard.lean local-check c4_rest c2_cap

The workflow puts c4_three first on its runner. The two no-fork files below C7 are one generation deeper than the 20 leaves. They require their own profile reductions on main before filing. No command in this kit files a PR.
