# Partial checkpoint, 2026-12-19 23:24:14 UTC

H₂ remains open. No submission. Base 9d047ac0737372fd818fe53130ce2ac33ea6af54.
Lean 4.33.1, x86-64 Linux, 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.

| Item | Evidence | Pending |
|---|---|---|
| Pinned dependencies | 6,687 of 8,970 modules have successful compiler stamps and matching objects | 2,283 in manifests/pending.txt |
| Archive chain | 4,095 modules in the contiguous chain and 24 extra modules in guarded-through-6627. All match by hash. | Clean Lean restore reached 3,570. The extra 24 depend on earlier live files. |
| Live only | 2,568 modules, 15,408 files, 1,655,020,912 bytes | No verified independent copy. The two compressed manifests contain only hashes. |
| Cases 0–4 | Prior case audits, including the 2–3 joint import and Census.four_crossings_impossible | Use matching objects and collision fixes. No case replay requested. |
| Cases 5–7 | Recorded individual results in the base repository | HigherJoint.lean combined import running, no verdict at snapshot |
| Local upstream | LocalBound.lean targets the pinned parent H2 and checks the literal bound | Full import and axiom report pending |
| Official | FinitePrefix.lean passed code lint. Its conditional bridge and agreement with CaseWitness were audited on a definition slice. | Missing finite exclusions under allowed imports, full checker verdicts and recorded submission |

## Private inputs

The 7,185 paths in manifests/private-inputs.sha256 are relative to the private input root. They cover proof banks, compressed containers, and dependency archives. Verify them with sha256sum -c from that root. Keep the live delta separately under bobjs. Neither inventory contains file contents. Source and object versions must agree. Keep the original private logs, the compiler and the pinned upstream checkouts. Do not publish the private tree.

For dependencies restore BoardMath.tar.zst, math-2353/archive.tar.zst, then the archive entries of base3570.txt and to4095.txt in order. Use tar --zstd -xf for tar archives and leantar -x for ltar files in the destination. Overlay guarded-through-6627.tar.zst and the private live delta. From that directory run

    gzip -dc "$CHECKPOINT"/manifests/{stored,live}.sha256.gz | sha256sum --quiet -c -

## Native integration plan, held for approval

Use a separate persistent x86-64 Linux machine. Plan for at least 200 GiB free SSD and 128 GiB RAM, preferably 192 GiB for page cache and imports. These are planning allowances. No full native run has measured the peak. The 4,371 indexed higher objects alone expand to 101,643,595,528 bytes. The two arguments below are the private root and an existing empty directory on persistent storage. The expander verifies inputs, expands each packet once and retains checked files for restart. No guest or on-demand decompression is needed for the subsequent import. From this checkpoint directory after private restoration and approval run

    sha256sum --quiet -c SHA256SUMS
    python3 expand.py "$PRIVATE" "$BANK"
    LEAN_PATH="$BANK" bash check.sh higher "$LOGS/higher.log"

Require checked_five_to_seven and only propext, Classical.choice and Quot.sound. Preserve logs and hashes. For the upstream stage use the exact pinned sources, with Mathlib and dependency source trees under $BOARD_TMP/bmath and FormalConjectures under $F. The serial scheduler skips modules with both stamps and objects. Check pending-upstream.txt after exit.

    python3 -u schedule.py FormalConjectures.Wikipedia.SnakeInTheBox
    test ! -s pending-upstream.txt
    LEAN_PATH="$PARENT:$BOARD_TMP/bobjs:$C234:$BANK" bash check.sh local "$LOGS/local.log"

PARENT must contain the compiled pinned OMAReductions parent, C234 the absolute colon-separated checked case directories. Use link-fix for the renamed four-crossing objects, ahead of the original modules. Preserve the distinct two-crossing Roots, Link and Part014. Check all object collisions by hash and module name before assembly. The commands are staged, not executed. Do not use the local assembly as a submission.

## Official track

Use a clean merged open-math-agents tree with the blobs in official/ and the pinned FormalConjectures checkout. The official helper requires a complete source-only proof named
`excludeWords : ∀ k, 2 ≤ k → k ≤ 7 → ¬ WordPrefix.Witness k`
within the file limit. That proof is outstanding. No private imports or generated proof banks are permitted there. Only after providing it run, for each i in 1, 2, 3, in clean checkouts

    bash official/check-leaf.sh "$i" "$BODY" "$LOGS/leaf-$i.json"

This runs the local checker only. Confirm the exact upstream target and accepted proof workflow before submission. No checker acceptance or Left to Solve entry is claimed.
