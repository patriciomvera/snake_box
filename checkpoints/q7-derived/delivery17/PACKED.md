# V36a33 packed resolution replay

Linux Lean 4.33.1 checked the following component with the existing higher-crossing library.

    Higher.packedV36a33 : Higher.Seven.Done [0,36,40,48,33] [(31,34)]
    'Higher.packedV36a33' depends on axioms: [propext, Classical.choice, Quot.sound]

The previous [monolithic diagnostic](RESOLUTION.md) hit the memory limit. The replacement uses ordinary kernel reduction over 61 consecutive windows of at most 512 resolution steps. The source keeps precisely the derived clauses required across windows plus the final empty clause. Over.lean checks every saved value at its actual address before carrying it to the next window. The proof uses no external packet loader. Pin connects the 1,158 archived input clauses to the physical witness. The join applies Q7.VReach.finish. The derivation reproduces the archived 30,839 steps. It uses no solver.

The 16 independent segment modules took 975.566 summed wall seconds with three concurrent workers, peaking at 3,791,840 KiB for one process. The joined theorem took 2.146 seconds. See packed-metrics.json. The 443,481 source bytes exclude supporting imports and the other C7 obligations. The official checker has not evaluated this as a standalone submission. Neither C7 proposition gets credit. A complete export also needs the other eleven shared groups plus the profile-specific bridge.

The public checkpoint includes the generic Lean library, hashes, audit and replay script. The inputs and generated bank-specific payload remain private. In a separate extraction of the matching private archive set LEAN_PATH for the checked higher library and run bash packed-replay.sh from the public checkpoint by absolute path. The archive includes the same script as replay.sh. The archive hash verifies the local copy only.

Private source archive SHA-256 is ea0ba1efc3b5d5a3450f16ab858cfe4869932c33c381e96940e4bc6b1f716790.
