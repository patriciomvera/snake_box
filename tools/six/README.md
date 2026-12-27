# Six-crossing exclusion

Linux x86-64 Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. Use its lean and leantar, Python 3.11+, Bash, zip, unzip, gzip, and GNU coreutils. The five input ZIPs supply text LRAT, the exact CNFs, the hashes of the resolution records and the selected clause IDs. No solver or network access is needed for checking.

The unconditional result is Higher.six_crossings_impossible in FinishSix.lean. The fresh import and axiom audits are in final-restore.log. The five roots have fourth ports 9, 7, 11, 25, 33 in proof order. Coverage leaves 4, 21, 18, 3, 3 representative pairs respectively. The proof uses Higher.pickExtra for the two remaining double columns, Sheet.cut for capacity, Higher.transfer for checked coordinate permutations and XOR translations, and the existing R7 and R21 results. Each group is checked on one symbolic formula. The witness lemmas in Forty.lean and Family.lean justify weighted losses, the selected pairs and unavailable columns. Resolution proves a contradiction on the exact subset of clauses retained after trimming. The final proof uses Higher.sixOfFive, which already incorporates the port-31 donor.

## Required foundation

Use Higher-base.zip with SHA-256 5dbb8fc92cf8a85104c74379486f0f8c95bcc9af6c7749c46c0ad4da8b1633a1 and the existing SixFinish checkpoint. Let D contain the extracted SixFinish files, ExactBridges.zip, both R21/R7 inputs and their four sealed ZIPs each. Run from D once.

    sha256sum -c SIX-SHA256SUMS
    for p in R21 R7; do
      for i in 1 2 3 4; do unzip -qn "$p-sealed-$i.zip"; done
    done

## Portable replay

Unzip SixFortySources.zip into a new directory OUT. Put G9-inputs.zip, G7-inputs.zip, G11-inputs.zip, G25-inputs.zip and G33-inputs.zip in OUT. Audited applications in audits/ are included for comparison. The portable kit reconstructs the new compiled packets. The live local checkpoint also has all the compiled banks. For a straightforward restore use a Linux machine with at least 32 GiB of RAM and 45 GiB of free disk space. The final import uses about 15.6 GB of uncompressed packet objects. Work on an ordinary disk when available.

    export D=/path/to/ExactSix OUT=/path/to/Forty BASE=/path/to/Higher-base.zip
    (cd "$OUT" && sha256sum --quiet -c INPUTS.sha256 SOURCES.sha256)
    mkdir replay assembly
    (cd replay && bash "$OUT/replay-sources.sh" "$D" "$OUT" "$BASE")
    (cd assembly && FILE_LIMIT=30000000000 bash "$OUT/assemble.sh" "$D" "$OUT" "$BASE")

Use a new replay directory to resume after an interruption. Keep OUT with its saved packets. Completed group manifests and per-packet .ok files allow reuse. The claim is limited to crossing six.

## Compiled checkpoint

With the existing compiled banks in OUT, check CHECKPOINT.sha256 and use the assembly command alone in an empty directory. On this Cloud machine the tested memory-saving settings are MATCH_LOCAL=1 and FILE_LIMIT=8900000000. They permit read-only use of matching local base objects after digest verification and RAM file handles for archive overflow. Without MATCH_LOCAL, only the extracted foundation is used. Every packet is checked against its saved SHA-256 after extraction.

The columns of measurements.txt give the fourth port, number of resolution packets, raw LRAT bytes, solver seconds, sum of timed Lean resolution-packet seconds, and packed bank bytes. These timings omit bridge builds, trimming, compression and assembly.
