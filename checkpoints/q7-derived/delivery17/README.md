# Remaining delivery work at 9393170

27/40 after C2.H2.H3, C3.H3.H3, [C2.H3.H2](MID26.md) and [C3.H2.H2](ZERO25.md). See [the disjoint split](plan.md). All four trees passed the unchanged official client under staged ancestry. No upstream submission or merge is claimed.

Run `python3 audit17.py /path/to/empty/output` from here with the adjacent q7-terminal checkout. The audit checks the four roots recursively against the receipts and extracts twelve deterministic source-only ZIPs. Check them with `sha256sum -c /absolute/path/to/exports.sha256` from the output directory.

Hold all batches for the exact upstream ancestors. For each root submit stages in numerical order with an unchanged merge between stages. The [phase loop](https://github.com/lefttosolve2/open-math-agents/blob/ba84d107eed2626d38dc6e00a91608210fa292d9/tools/batch_pr.sh#L916-L970) builds proofs on accepted reductions. Two dependent reductions require separate stages. Recheck current upstream paths and ancestors before submission.

## Initial inventory at 9393170

The rows are the twelve C4–7 applications from batch18. Groups overlap. The inventory matches **37/37** C5–7 stored trace inputs by size and SHA-256, reading the seven ExactSix and F61 ZIP members directly, H5 as ZH5 and the FiveNew and Seven gzip inputs as stored. Compare expected hashes with batch18/sizes.json. Decoded hashes are over the uncompressed proof. The other 29 numeric keys are sampled C4 bank files, not a coverage claim. Archive log fingerprints are historical evidence only. No private data is included. V36a33 uses an external proof loader. Its small compressed size alone cannot establish an admissible standalone proof.

## Component checks

Use Linux Lean 4.33.1 (819816b2), one thread and the pinned Mathlib modules. In a temporary copy of halves run

    cp C2/{Light2,Lit2_30}.lean .
    sed -i 's/^import QBase$/import Mathlib.Data.Finset.SymmDiff/' Light2.lean
    export LEAN_PATH="$PWD:$LEAN_PATH" LEAN_NUM_THREADS=1
    ulimit -s 65536
    for n in Kernel Sound Table Tab0 Tab5 Light2 Lit2_30; do
      /usr/bin/time -v timeout 150 lean -j1 -s65536 -o "$n.olean" "$n.lean" || exit 1
    done

Light2 uses a smaller local import because the aggregate Mathlib object is absent. No proof bodies changed. Timings are elapsed seconds with per-process peak RSS in KiB from getrusage. Tab0 and Tab5 are separate groups of classification certificates. Lit2_30 is the largest C2 endpoint source file. These are component checks only. They do not measure full official costs or establish an exception to the file limit.
