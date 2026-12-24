# Portable resolution component for the higher-crossing banks

Run in a clean directory with Linux Lean 4.33.1 and just the three public sources.

    export LEAN_PATH=.
    for k in Replay Store Interface; do lean -j1 -o "$k.olean" "$k.lean" || exit 1; done

Replay.sound uses an unconditional resolution lemma. For any two satisfied masks it returns a satisfied mask, regardless of whether the computed pivot is useful. It takes the binary logarithm of the even positions in the first mask whose opposite literals occur in the second and divides by two. Replay.safe proves that a sequence of packed 30-bit instructions, each holding two 15-bit addresses, preserves satisfaction throughout the binary store. This also covers overwrites and lookups of repeated leaves. Replay.init supplies the store invariant from leaf clauses. Replay.finish needs a checked zero result in addition to that invariant.

## V36a33 feasibility

Replaying the saved LRAT hints as resolution recovered the exact 1,158 root masks and the original packet digest 5dbbdb0267f1609a8ada31693c6ac07599e3dcf73e06af055dcfbd9359235db6. All 30,839 resolution steps had unique matching pivots. The packed root and instruction modules occupy 30,831 and 235,268 bytes respectively before the witness link, support library and assembly. There is no claim that the resulting full submission fits. Private data is excluded.

A direct encoding of the initial masks timed out at 150 seconds. Packing the initial literal positions into 13-bit fields let the seed module check in 0.962 seconds and a 1,024-step prefix output check in 2.184 seconds. This measurement checks one output, not every clause or the final contradiction. The full computation exceeded the 12 GiB headroom target. Do not rerun the same direct expansion. The next step is to use opaque intermediate equalities at selected dependency boundaries and account for their extra source bytes. The root-to-witness link still needs conversion. No public reduction or provenance claim about either C7 target follows from these diagnostics.

The full packed local computation ended on a cgroup OOM kill after 302.191 seconds, at 15,667,756 KiB observed peak RSS. The generic library was rechecked from an isolated copy afterward. No official check was launched for this component.
