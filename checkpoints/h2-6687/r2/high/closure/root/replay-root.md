# End-to-end replay

For a stock Lean consumer, run bash replay.sh /absolute/BoardMath.tar.zst from the extracted ZIP root. Alternatively set MATH_ROOT to an absolute directory of BoardMath bobjs and run bash verify.sh. The files needed are listed by sha256 in mathlib.sha256 in this folder, relative to that bobjs directory. verify.sh runs the exact high, low and parent applications. To check only the pinned source selection, use python3 -B lower/check-upstream.py "$L". L denotes the private integration-4e7/lts-counts directory with FC-fresh and current.

## Original producers

The full producer route requires the pre-existing private checkout layout and the bank inputs listed by the pinned manifests. These files are not embedded in this compact consumer archive. The higher-bank kit includes the reader and its native build instructions. For Three and Four use the following commands from a fresh source-only copy of this directory, with no preexisting Api object files or logs. Natively compiled Linux Lean 4.33.1 and leantar must be on PATH.

    export W=/absolute/private-root
    export L="$W/integration-4e7/lts-counts"
    export N="$L/units/highmod/nativeNext"
    export BANK=/absolute/new-staging/three
    bash private-piece.sh Three
    export BANK=/absolute/new-staging/four
    bash private-piece.sh Four
    bash produce.sh Parent

Use an independent empty directory for each BANK. The original root path counts and sources are pinned by inputs.sha256, lower-inputs.sha256, parent-objects.sha256 and the source input manifests. The Three reader exposes only ThroughThree, AxisAdapter and Root. The C3 module LowClosed must not be shadowed by the later identically named legacy lower assembly. Four imports Census.four_crossings_impossible separately. Their common proposition uses the exact portable_cases characterization, with an arbitrary axis and actual ordered path. The new JoinLower application uses no precompiled aggregate LowClosed. For the final stock test, with UPPER pointing to the fresh stock modules built by verify.sh, use

    MATH_ROOT="$L/local-base/bobjs" UPPER="$UPPER" OUT="$PWD/check-new" bash downstream-split.sh all

The three individual import checks require the archived C2/C3/C4 and pairing objects. Do not rerun any searches. The complete upstream project and checker are separate from this local definition slice.

The external workspace must match the original input manifests. In particular, retain integration-4e7/c2-live, the C3 bank at Q7-C3-Linux-4e7f227/bank with snake_box/src/three/complete/dependencies.sha256, Q7-C3-Extended26.tar.xz.sha256, Q7-ThreeClosed.tar.xz.sha256, the compiled objects under integration-4e7/lts-counts/units/native/objects, and the paths in integration-4e7/four-direct.tsv. C4 also needs the archived objects in integration-4e7/recovered-c4, the link-fix package and the five archives in matched-staging.tsv. These are producer prerequisites only. The stock consumer requires the package with its matching interfaces, Lean, Python and the small Mathlib slice.

The original executable aliases a C3 proof and an aggregate low proof as LowClosed. The split export isolates them under separate import roots. Their object hashes are different and neither should overwrite the other. No solver jobs are run by the scripts.
