# C2.H2.H4 shared prefix checks

Base a4fe709941f6c9fa002b1639ee35b060c9a8930b, Lean 4.33.1, Linux. The original candidate and CenterPrefix are in ../shared24. Ledger 19/40. No official verdict.

Joint24.both shares every left prefix among the 13 possible stopping lengths. For disjoint arms, all vertices except at most one successor on each arm lie in the union of the two trimmed free sets. Joint24.jointSize proves this bound. Joint24.exclude uses the original normalization and proves the exact witness exclusion conditional on the joint checks for the middle catalogue. Joint24.cover_ok certifies a bit-mask traversal of the original frontier. Its unrestricted six directions form a safe superset. This proof does not assert that all node checks pass.

Replay from this directory in the pinned warm Lake environment. Use a clean directory for object output.

    obj=$(mktemp -d)
    export LEAN_PATH="$obj:$(lake env printenv LEAN_PATH)"
    lean -j1 -s65536 -o "$obj/CenterPrefix.olean" ../shared24/CenterPrefix.lean
    for m in CenterJoint CenterBridge JointFirst CenterCover
    do
      /usr/bin/time -v lean -j1 -s65536 -o "$obj/$m.olean" "$m.lean" || exit 1
    done

JointFirst checks the same pair as CenterFirst. The earlier all-length comparison took 60.869 seconds and 7397392 KiB peak RSS. The new check took 8.177 seconds and 3329292 KiB. Process times include imports. See joint.json for the audits.

## Color capacity and frontier partition

The main variant uses ColorArms and ColorBridge in place of CenterJoint and CenterBridge. Keep the two alternatives in separate Lean files to avoid declaration collisions. Run the same loop with Reach NodeOne ColorArms ColorBridge ColorFirst RootColor after CenterPrefix.

Joint24.lower applies the alternating-color count after removing the first available successor on each arm. At 25 edges there must still be at least 11 vertices of each color in the union. Joint24.sizes verifies 1228 table entries, 460 rejected before arm recursion and 768 requiring further proof. Joint24.rejects excludes every entry in gone. Joint24.exclude still needs full coverage and the remaining checks. The first retained pair took 5.870 seconds on the same local machine as JointFirst.

The unpartitioned coverage diagnostic without reachability hit an allocation limit of 8900000 KiB virtual memory. Reach retains the region check and visits a superset of allowed directions. NodeOne certifies the four children of the second saved state once each, then joins by Joint24.branch. Node zero already has a proof in ../shared24/CenterNode. These checks do not constitute an official result.

## Residual and timing inputs

Residual imports RootColor and verifies that the 32 lists of 24 retained endpoint pairs concatenate to exactly Joint24.alive. CenterDraft is a standalone candidate, pending complete verification. TimingCenter tests only the kernel declarations for 16 retained pairs and six frontier states in the pinned Mathlib environment. It contains timing commands absent from the draft. No submission checker or limits changed.

## Exact parent assembly

Compile ../shared24/CenterNode, Reach, NodeOne, ColorArms, ColorBridge, ColorFirst, RootColor, Residual and CenterAssembly in that order with the common CenterPrefix. The definition of H4 is copied byte for byte from the pinned parent. The local theorem exactAssembly consumes node0, node1, armTest, the exact residual and the frontier identity. It takes two internal verification conditions for the remaining states and pairs. Its audit uses propext, Classical.choice and Quot.sound. It is a diagnostic, not an upstream reduction or acceptance. The standalone draft retains the full list of checks and does not import these test modules.

## Internal neighbor constraint

Use RootColor and Reach from the earlier checks. Replay Degree, OddPool, DegreeWitness, DegreeBridge and Count0 (the latter also imports Residual). Joint24.by_degree uses the exact ordered arms. At least eleven odd vertices occur after dropping the first successor of each arm. At least ten still occur after dropping the final vertex too. Whenever the odd pool has at most twelve sites, all but at most one must be used. CenterDegree.selectBits checks the full pool and possible single omissions. Any vertex adjacent to three retained odd vertices is unavailable by inducedness. Each internal odd vertex needs two distinct remaining neighbors. CenterDegree.gate proves this necessary condition. Count0 is the first exact filtered block.

The pinned runner profiled 16 original shared-arm calls in 65.256 seconds and six frontier states in 52.841 seconds. The measured commands use the same coverage recursion as the degree variant. No claims of acceptance from these diagnostics.

## Complete arm checks and conditional assembly

On the archived 1228 pairs, the color capacity theorem cuts 460, the degree check cuts 750 more in 32 blocks, and the 18 remaining joint arm checks all pass. ArmLedger.allArms and degreeSize certify this join. The first simp-based join exceeded 85 s. Explicit append_pass and pass_cons brought the join to 1.897 s. The block processes summed to 87.386 s, the surviving pairs to 107.747 s, including separate Lean startup and imports.

Closing24.exactAssembly uses the public parent definition with only the middle coverage beyond nodes 0 and 1 as a hypothesis. It checked in 1.735 s. Neither this result nor the component measurements constitute an official verdict. Candidate 434033bfac5cda630187746921275b2da1691df8 supplies all 116 nodes inline, splitting node 0 like the rest. Its parent SHA-256 is 7016f4945377d5915190da3c42760c931527decb1c9397307008d05ac9d314ab.

After the preceding modules, with CenterNode from ../shared24 and NodeOne from here, replay using the same object path and Bash.

    for m in Count{0..31}.lean Pair[0-9]*.lean ArmLedger.lean Closing24.lean
    do
      lean -j1 -s65536 -o "$obj/${m%.lean}.olean" "$m" || exit 1
    done
