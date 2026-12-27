# Odd 422 archived source conversion

Two complete candidate trees, 42221 (013446) and 422124 (003456), sit in checkpoints/q7-odd-42221 and checkpoints/q7-odd-422124. They are unverified by the official OMA client. No original proposition is claimed. Avoid submitting or queuing the superseded 177b5ce2 proof files.

All 322 signed clauses in the 13 outstanding targets matched their archived resolution nodes, including the nested 422124 permutation. See targets.json. The remaining eleven groups have no full candidate package here. The bridge, root links, exact target arrays and LRAT SHA checks are in convert.py. Only archived pivots and witness-linked roots are used. The converter specializes a stored proof under the target literals. It partitions oversized proofs at an existing pivot and emits a legal occupancy disjunction under the same witness. No SAT or path search is involved.

The unchanged lint at 26b4f6bc54ca49aa93a9f51111849daac01d9519 passed on every final candidate. The unchanged validate.py staged the 42221 root and the longest ancestry of each tree. This is static validation only. Representative standalone tests used Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 with import Std and the exact direct parent definition. The original unsplit 422213111122 exceeded the memory limit at both 3200 and 6200 MB. Splitting within the proof using checked Store4 transfers passed at 6000 MB, 384.35 seconds, exactly propext, Classical.choice and Quot.sound. Final tested SHA-256 8077f056e546ba01932a301c1b2a657a37b34b8a1064f338a49acf414d09784a. This is not a guard or a client receipt.

For private reproduction, put Q7-four-A.zip, Q7-four-B.zip and Q7-four-C.zip in private scratch outside the repository. Use a separate empty scratch directory with these files for each command sequence. BASE is a local source checkout at 877937c839bd3412561f77691e7b629f8b107a85. TOOLS points to this directory. Use Python 3.11 or later with assertions enabled.

    python3 "$TOOLS/convert.py" "$BASE" --audit

In a fresh scratch directory, use either 42221 or 422124.

    python3 "$TOOLS/convert.py" "$BASE" 42221
    python3 "$TOOLS/finalize.py"

The result is in segmented. The final assertion verifies the complete manifest including per-file hashes. Keep scratch, backups and certificates private. Only the authorized public Lean files are included in the candidate directories.

## Deep cuts outside the two published trees

The original binary conversion of 42213 reached a 242-character module basename on branch 4221332111111221111211221211. A Lean 4.33.1 Lake probe on a Linux filesystem with NAME_MAX=255 failed to remove the .olean.server.hash output (“name too long”). The one-level shorter probe built successfully. The unfinished binary conversion already contained 1,153 files and occupied 179 MiB there. It is superseded.

For a depth-limited conversion of an unregistered group, use quad.py instead of convert.py in the instructions above. It combines successive archived occupancy splits into three or four genuine cases and checks the resulting output name. The same finalize.py applies. The exact failing ancestry now reaches 4221332111123121321. The connected reduction proof bodies in ancestry/whole.lean compiled locally with the original H3 definition and pinned Lean in 4.12 seconds. The log contains all 15 axiom audits. This is an isolated ancestry test with Std, not an OMA candidate, not a terminal proof, and not a verification of the ungenerated siblings.

    lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false ancestry/whole.lean

Only 42221 and 422124 have complete candidate trees. The 11 other keys in targets.json have exact archived mappings and require conversion, staging and verification. No modular checker exception was used.
