The producer completed and exited 0. The surrounding shell then failed to parse its final lines after the Three import-path fix had changed the script on disk. The Four command and the source of noFour were unchanged. The completed export was kept. The remaining checks were run separately on the finished files. The current private-piece.sh passed bash -n. The downstream stock import and guarded full application passed.

To verify these files from the consumer, run the following in lower.

    sha256sum --quiet -c sources.sha256 ApiFour.sha256
    grep -Fx COMPLETE ApiFour.log
    grep -Fx 'exit 0 seconds 1438.42 rssKiB 13936328' ApiFour.log
    grep -F 'kernel theorem noFour uses' ApiFour.log | grep -F 'Census.four_crossings_impossible'
    grep -Fx "'noFour' depends on axioms: [propext, Classical.choice, Quot.sound]" ApiFour.log
