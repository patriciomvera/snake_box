# Q7 maintainer replay, local checkpoint 1c431d3

Keep these inputs private. Linux x86-64, stock Lean 4.33.1 (819816b2e0a3bf405af45ae5c7af2491d8f5bee6), Python 3.11+, Bash, unzip, gzip, xz, zstd and GNU coreutils. Extract one archive per fresh directory. The external Mathlib dependency BoardMath.tar.zst is pinned by Q7-H2-SHA256SUMS. Use the exact bobjs root with mathlib.sha256. See UPSTREAM.lock for the definition pins. This is a local pinned definition slice, not a submission to the official checker.

    sha256sum --quiet -c SHA256SUMS
    unzip -q Q7-H2-local-final.zip -d consumer
    (cd consumer && MATH_ROOT=/absolute/bobjs bash verify.sh)

This application check uses the archived producer interfaces. It rechecks their consumers and the exact local theorem in join/Bound.lean. The saved run is consumer-audit.log. The other embedded ZIP documents how to reproduce the interfaces from archived objects. Its external input set is separately pinned. The private object banks are not embedded.

## Upper source candidate

upper/face/HighClosed.lean proves upperMinimum of type OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H2. This branch uses a minimum-axis hypothesis. The graph starts at the 18 consumer exports. The 6334 source files cover the transitive imports at module granularity. They include declarations not needed by the final proof. No minimality claim at declaration level. All 39 formula and trace sets are in upper/cert. The checker reads packet files during elaboration.

    python3 replay.py inventory
    python3 makecert.py upper/cert/V36a33 trialV
    bash refutation.sh
    python3 makecert.py upper/cert/G9 trialG
    bash checkG.sh
    python3 makecert.py upper/cert/P127 trialP

The first two isolated checks extract the resolution primitives from the actual source and replay the saved refutations with stock Lean. They do not prove that a witness satisfies Roots. P127 checks reconstruction hashes only. For a full source experiment use a separate large Linux host with hundreds of GB of working space for uncompressed certificates and objects.

    MATH_ROOT=/absolute/bobjs python3 replay.py /new/empty-output-path

The driver verifies order, rebuilds in isolation and exposes only interface facets to the public application. The full source run is untested. Reconstruction outside the tested groups, recovered source variants and memory limits on large imports remain to be verified. Do not count the inventory check as a kernel replay.

## Lower partial source recovery

lower/face/LowerCheck.lean gives lowerChecked of type OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2.H1. The graph covers 6761 available modules and stops at the imports in lower/gaps.txt. Supply Extra452.lean and Q7TwoCrossingsFinal.lean and trace their own dependencies before a full source replay. The 32 C4 trace locations are in lower/trace-index.txt. A ! separates a nested ZIP from its containing ZIP. For one independent resolution check use

    bash checkZ.sh four/Q7-123556.zip

This is an isolated refutation. The bridge and witness exclusion are separate obligations. The source packages share join/ and contain the corresponding branch only. Resolve CountTransport and CertifiedCrossings from lower/src for Bridge. Keep the public slice separate from the private module trees. Use the consumer's downstream-split.sh for assembly.

Both unmodified source graphs alone exceed 4 MiB before inclusion of traces. A single source text with private imports and arbitrary sidecar reads is not an official submission. No general lower bound on the size of a different proof follows.

## Public verification record

The ZIP files are private. Their exact SHA-256 values are in packages.sha256. The upper and lower manifest chunks list the extracted inputs, excluding the manifest itself. Every archived entry listed there was read back through the ZIP decoder and compared to its SHA-256. Run the scripts from inside the matching private extraction. This public directory alone is not a replay bundle.

The parent application was tested against the archived interfaces on Linux. The 4202 external producer inputs listed by the private producer manifest were present and matched their hashes. Source replay is a separate test. The exact original composition is fromMinimumClasses lowerChecked upperMinimum in 1c431d368c16830dcd99be76435758721e945d42.

| Scope | Checked here | Still required |
| --- | --- | --- |
| Lower | 27079848 Lean source bytes located. Cert123556.refutes from one packet | Two source frontiers, full lower producer replay |
| Upper | 69655888 Lean source bytes located. CertG9.refutes from nine packets and V36a33.refutes from one. P127 rebuilt all 28 packet hashes | Full producer replay including witness links |
| Assembly | Local consumer axioms in application.log | Official whole-proof format and acceptance |

The two unmodified producer graphs exceed even the 4 MiB exception without any certificate files. For example the unsliced P127Roots file alone exceeds 512 KiB. The packet readers depend on external files. The isolated refutations cannot stand in for a public leaf. No new official verdicts or reductions are credited. Keep the four requested size exceptions on hold.

## Lower supplement

The later [C3 supplement](C3.md) supersedes the Extra452 gap above. Nine pinned input archives matched, including the predecessor Q7-C3-197.tar.xz. Inside that chain 4135 additional source files were recovered. All 61 conflicting Donor24 choices matched the source digests in the continuation's checked seals. The graph for ThreeClosed now traverses 9673 sources without a missing module name. A clean source build remains untested. The combined lower graph reaches 10896 files and stops at Q7TwoCrossingsFinal. See C3.md for the exact missing input name and hash. The compact resolution package also passed new-directory replays of the C4 and C7 refutations, recorded in fresh.log.

Run python3 preflight.py /directory/containing/all/four/zips from this directory. It compares each archive digest, reads every member and recomputes the dependency counts by tracing imports. Results are in preflight.log. Counts across branches overlap. Upper uses the union of the isolated producer exports and lower uses the combined graph with the supplement applied. These are import closures, not minimum theorem sizes. Source byte counts exclude the face, join, scripts and private certificate inputs.
