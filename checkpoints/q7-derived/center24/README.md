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
