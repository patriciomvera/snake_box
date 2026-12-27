# Independent local applications

With R2 the absolute restored integration-4e7/lts-counts path and Lean 4.33.1 active, run here on the private definition slice.

    (cd "$R2" && sha256sum --quiet -c units/restore/local-checks.sha256)
    export LEAN_PATH="$R2/units/diag:$R2/verified:$R2/../shared-counts/diagnostic:$R2/local-base/bobjs:$R2/../shared-counts/private-defs:$R2/../continue-863/pair-restore/objects"
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false NativeLeaves.lean

Modular.combine has the same target as AxisAdapter.high and uses the checked split in Children. Modular.same uses proof irrelevance. The nontrivial content is in the three individual maps via portable_cases. This private file has no role in the format for the public checker.

The first pending native application is crossing six. With a fully verified, expanded six-only bank on persistent Linux, keep the above LEAN_PATH, set BANK to the bank directory and run the following from this directory. This is a future command. Its capacity precondition was not satisfied here.

    d="$(mktemp -d)"
    cp NativeLeaves.lean "$d/"
    cd "$d"
    export LEAN_PATH="$d:$LEAN_PATH:$BANK"
    lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o NativeLeaves.olean NativeLeaves.lean
    printf '%s\n' 'import NativeLeaves' 'import FinishSix' \
      'theorem sixMinimum : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H2 := Modular.six Higher.six_crossings_impossible' \
      '#oma_guard proof sixMinimum OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1.H2' \
      '#print axioms sixMinimum' > SixMinimum.lean
    lean -j1 -s65536 -DautoImplicit=false -DrelaxedAutoImplicit=false SixMinimum.lean

Use FinalFive with Higher.five_crossings_impossible and Modular.five for H1, FinalSeven with Higher.seven_crossings_impossible and Modular.seven for H3. Independent reports do not establish an unconditional application of the combined theorem. That still requires integration in one verified environment or the completed public reductions.

## Measured constraints

The transitive source-import sets were matched to guest567-full.tsv and Higher-base.zip. Common files are included in each row. Sizes are uncompressed object bytes. The last column excludes all already matching expanded objects found in the workspace.

| Import | Objects | Total bytes | Additional bytes |
|---|---:|---:|---:|
| FinalFive | 4,463 | 59,227,911,832 | 58,903,759,168 |
| FinishSix | 2,605 | 15,838,929,096 | 15,647,312,752 |
| FinalSeven | 3,174 | 27,133,530,568 | 26,842,112,920 |

At preflight the writable overlay had 137,789,440 bytes available. The volatile mount had 9,441,316,864 bytes and the memory cgroup limit was 17,179,869,184 bytes. No separate persistent volume fitting the smallest case was available. No large expansion or native bank run was launched. Peak RAM for a one-bank application is unmeasured. The conditional map check took 5.01 seconds and peaked at 2,266,044 KiB.
