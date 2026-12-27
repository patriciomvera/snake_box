# Direct local joins for the odd four-crossing target and the six-crossing fork

This directory is a local replay kit. Do not submit it as an official proof. Its local imports refer to independently checked private banks. The official 28/40 ledger is unchanged. The public statement source pins are in statements.json relative to checkpoints/q7-terminal at f8e971c8a1e314933306240b42cd334ab4b7659c. The two accepted pair6 source bodies are inlined after their imports in SixCheck26.lean. No archive or compiled object is published here.

Use Linux Lean 4.33.1 commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, leantar, Python 3.11 or newer and Bash. Run each command separately from this directory. Use a private restore of the same banks. Set LEAN_PATH to the checked dependencies first.

* Odd requires Routes, the nine Rows modules, their geometry and root definitions, and the original Q7 foundation. The saved workspace uses /workspace/four/checked, /workspace/four, /workspace/finish, /workspace/coverage/release/build.4ND0Kj, /workspace/import001247/objects and /workspace/Donors/four-defs plus the paths from the archived four-crossing assembly. Run `bash replay.sh odd /workspace/integration-4e7/recovered-c4`.
* Six requires the pinned Mathlib objects, Higher base, Six modules and R7Bridge and R21Bridge with their link dependencies from ExactBridges. Run `bash replay.sh six /workspace/higher/resume/next/ExactSix`.

Both commands check the archive hashes and restored object hashes in private-hashes.json. They load the restored objects from memory without unpacking an entire bank on disk. Reserve 6 GiB of free RAM and at least 64 MiB in /dev/shm. No path search, SAT run or certificate regeneration is involved. The per-module audit files are exact expected outputs after whitespace normalization.

OddArchive.complete uses oddCover and routeOdd with the nine set donors. This bypasses the partial public tree locally. odd83.json records restrictions of the original resolution DAG for its twelve missing 012447 positions before the direct unit child was staged. The automorphism test checked inclusion of occupied and absent pins under all twelve set stabilizers, keeping layers fixed. It gives no direct match to a previously accepted terminal. The remaining 422 position is a coverage implication requiring four additional geometries. These are delivery gaps until the official checker accepts the corresponding public files.

ApplySix.link27 reconstructs the sheet and derives the exact crossing count. The two use lemmas bind the exact R7 and R21 clauses. ApplySix.full applies the accepted three-input join. ApplySix.sibling uses the archived reuse6 proof. All three original statements require official delivery separately from these local checks.
