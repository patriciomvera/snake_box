# Restore the seven-crossing proof

The target is `Higher.seven_crossings_impossible : ¬ SnakeAllCrossings.CaseWitness 7`. The four parent port sets are proved together in `Higher.sevenParents`. This set does not assemble H₂.

Keep every file listed in the current SHA256SUMS together with SHA256SUMS itself in a directory named exports. Preserve exact names and byte contents. The earlier 69-entry list is an earlier checkpoint. A copy of a checksum list on its own cannot restore any proof.

Use Linux x86-64 and the official Lean 4.33.1 distribution (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6). Put its bin directory, including lean and leantar, first on PATH. Also install Python 3.11 or newer, bash, GNU coreutils and unzip. For native replay, allow at least 40 GiB free disk and prefer 16 GiB or more of RAM. The packed files expand to tens of GB of compiled proof objects. Use a new, empty destination on a filesystem that supports large files. The script creates the destination directory itself.

From the parent of exports, run

```bash
set -euo pipefail
(cd exports && sha256sum --quiet -c SHA256SUMS)
python3 exports/restore.py exports restored-seven
cd restored-seven/resume/next/Seven
bash native-import.sh
```

The import uses the checked final object. To compile the final theorem again against the checked dependency bank and repeat its fresh import, run `bash native-import.sh build` instead. Each invocation creates its own expanded directory. No solver is needed. Neither command rechecks earlier crossing counts.

The only permitted axiom list is `[propext, Classical.choice, Quot.sound]`. Inspect FinalSeven.lean, FinalSeven.log, FinalSeven.import and STATUS.md. Compare the stored audits with the fresh Audit.log. The seven-crossing proof assumes no minimum-axis condition.

## Archive layout

* Higher-base.zip.001 through .004 concatenate in number order to a 61,425,817-byte ZIP with SHA-256 `5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1`. restore.py does this and verifies the hash.
* Seven-Foundation files contain the Lean sources and 213 compressed dependencies above the base. The original TripleA and TripleB exclusions are among them. Seven-Coverage contains the checked reductions, geometry, bridge and route data.
* Each group has Input, Checked and Packets volumes plus binary slices of a gzip-compressed LRAT trace. The packets contain leantar-compressed modules, with per-module SHA-256 recorded in the .record files. Restore checks both the packed hashes and the group seals. Native import also checks every unpacked packet.
* Seven-Assembly contains the assembly source, parent theorem, helper scripts and recovery history. Seven-Final contains the final compiled object and evidence. The native path above is portable. The guest scripts document the Cloud low-disk run and assume its local VM tools.
* The 12 rows in STATUS.md refine the four larger roots. The counts in routes.json are retained pairs after cuts and transfers. Solver traces alone receive no credit.

The Cloud run used a clean extraction and an isolated x86-64 Linux guest. It served authenticated compiled objects on a read-only disk, compiled FinalSeven and then ran a separate Lean import. The native instructions use ordinary files instead. The export has not been confirmed on the recipient's own storage.
