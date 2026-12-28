# C4.H2.H1 remaining donor plan

Source-only proposal. No CI matrix or checker verdict. Never change an accepted parent. The public source graph at f9a7c8eb3b70ddf8307c4ad54dbd7913ab89fad8 and the earlier closure ledger identify 4242244 as the only unclosed child of 424224. Preserve the other 112 accepted nodes including the parent. The first three children of 424224 are closed. Baseline package identities and SHA-256 chains are recorded in baseline.json.

## Dependency order

1. Keep the 000356 work on 424222 independent. Its occupancy model and ports differ. Transferring a claim by index requires the same witness, physical tuple and valid mask proof. No import across sibling modules is allowed.
2. The existing 4242244 reduction depends on 42422441 and the three exact routing reductions 42422442, 42422443 and 42422444. Keep those statements and sources. Only 42422441 is a terminal. The other children partition the eight donor geometries in baseline.json. None of these jobs is authorized by this plan.
3. Start with 424224421, geometry 001247. Its proposed genuine reduction contains 180 common pairs. The 48 rewritten terminals project from those theorems in 6,536 places. Together with the original child reductions the 70 files save 187,171 bytes after adding the 18,539-byte header. The changed ancestor requires a new ancestry hash for every descendant. The complete static audit is in 001247/static.json. Before allocating more work, check the largest representative under this exact new lineage and retain any accepted receipt. Kernel status remains unknown.
4. For the other seven roots, the exact candidate ancestors passed static target lint only. Use the per-root ports and signatures in banks.jsonl, regenerate each pending descendant with the new immediate parent chain, and recompute its hash before allocating any work. Retain proofs outside the supported pattern. Do not replace a source if an active or accepted receipt uses it. Where an existing replay needs bounding, revalidate the donor-specific mask, alphabet, carry and witness binding before repacking. In particular the 001247 model uses three components of cut.
5. For each root, verify terminals first. Audit child files, exact source and ordered ancestry, guard and allowed axioms before checking each parent once. Join the three routing reductions only when their own respective 3, 3 and 2 roots have passed. Seal 4242244 only after all four children are closed. The same receipt audit applies to 42422 with 424221 and 424223 already sealed.

## Limits on reuse

The scan covers 29,140 terminals and 14,626 reductions beneath eight roots. Adding the three routing reductions, 42422441 and 4242244 gives 43,771 pending source nodes in the original tree. Across the eight families, 19,586,958 eligible occurrences are indexed before filtering for net byte savings. These count root proof terms, not eliminated kernel checks. The 160 other terminals lack the matched Claims4 form. No replacement count is inferred from these statistics.

The packed replay groups contain 3,413,678,804 bytes. Within-donor exact deduplication saves only 5,719 bytes. In 5,636 original reductions even the concatenated program payload alone exceeds 512 KiB. A shared root lemma reduces repeated physical proof text, but cannot make different programs identical. The archived ordered replay has large sampled live sets recorded in baseline.json. Those samples do not rule out other valid cuts. Do not schedule all leaves using these estimates.

## Reproduction

Use the pinned public package directories in baseline.json, with each package under BASE/<eight-digit group>/package. Restore its split indexes by the supplied restore-index.py. The source graph digest used by scan.py is 4186dc5abfe3a07119cd78479b0b3ae9826fd37415f88fe7fd3c5c53f592b450. The optional sibling out directory holds the same Lean sources gzipped under their numeric keys. For the static staging scripts, provide these gzipped copies by matching manifest.json to the public files, with a dedicated pinned OMA staging checkout containing the exact ancestor inputs. Use a fresh output and lint directory each time.

    python3 -B scan.py "$BASE" "$INDEX" > reproduced.jsonl
    cmp banks.jsonl reproduced.jsonl
    python3 -B collective.py banks.jsonl "$BASE" "$OUT" 424224421
    python3 -B static421.py "$BASE" "$STAGED" "$OUT" "$OMA_COPY"
    cmp "$OUT/static.json" 001247/static.json

For another root, use collective.py with its key and --ancestor-only, then check_header.py with the same four paths and key as the fifth argument. The generated files are candidates for offline review. No checker or proof bank changes are required.
