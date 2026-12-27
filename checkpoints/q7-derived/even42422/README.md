# C4.H2.H1 complete source manifest

The original has a complete candidate source tree at f9a7c8eb3b70ddf8307c4ad54dbd7913ab89fad8. Official acceptance is pending. The dependency audit starts from the registered original and rejects disconnected sources, inconsistent ancestor hashes, or a missing child. A source-complete manifest does not establish a kernel verdict.

The public base at 6f39e211a548f5ba7f2eae0bb2ba43e34f385ee6 and emergency tree 3d5caac8dad21c2e032af909942204c6773dc4e9 retain their exact files. The membership package covers every missing child of the 000356 and 112256 branches. Each entry passed the pinned source linter. The longest membership chain also passed the staged ancestor validator. All full checker verdicts remain separate.

Run `python3 checkpoints/q7-derived/even42422/assemble.py "$(git rev-parse HEAD)"` from a checkout of the source branch to reconstruct the ordered dependency digests. To reproduce the saved index byte for byte, pass the revision in index.json. A chain starts at the SHA-256 of the ordered binary parent digests. Each subsequent value hashes the preceding chain digest followed by the source digest, both binary. All declared dependencies, blob identities, file names and premise counts must match. 
## Reproduce the manifest

From the repository root with the source revision available, run

    python3 checkpoints/q7-derived/even42422/assemble.py f9a7c8eb3b70ddf8307c4ad54dbd7913ab89fad8 > /tmp/even-index.json
    cmp /tmp/even-index.json checkpoints/q7-derived/even42422/index.json

The index SHA-256 is 4186dc5abfe3a07119cd78479b0b3ae9826fd37415f88fe7fd3c5c53f592b450. Each node gives its package, source hash, ordered ancestry digest including the candidate, and direct arity. Match published receipts on the exact source, ordered input digests and checker pin before scheduling any further verification. An accepted reduction alone still requires its children.

## Check a selected candidate

Use the package paths in index.json. In each of checkpoints/q7-even-42422-42422442, checkpoints/q7-even-42422-42422443 and checkpoints/q7-even-42422-42422444 run `python3 restore-index.py` before checking SHA256SUMS. Restoration of all three archives of JSON metadata was tested and matched the unsplit originals byte for byte. The historical pending directory is superseded by the sealed packages and excluded from the index.

For a candidate with no existing or active receipt, enter its package and set GROUP to its full registered key. The runner requires a dedicated clean FC checkout pinned to 9097e2f90e66d2f6244209cb1c07f7120d17ec53 with warm dependencies. For example, after reconciling the queue, the invocation for the first coverage reduction is

    GROUP=even4_delivery42422442 bash check-leaves.sh check /path/to/dedicated-work

The newly converted membership and coverage sources total 12,312,348,555 bytes. The largest file is 524,281 bytes. Every newly converted candidate passed the pinned source linter. The deepest chain in each package passed staged ancestry validation. No new paid checks were dispatched. Use a sparse checkout for individual packages. Preserve the accepted source chain and share only proved helper theorems in genuine ancestor reductions.

## Conversion

Use a scratch copy of tools with Python 3, NumPy and g++17. Copy q7-terminal/cases.json to cases.json and the exact q7-even-emergency directory to em. Only owners of the verified archives can regenerate from raw and raw2. No private input is included. The original SHA-256 manifests are enforced in convert.py and donors.py. Compile `g++ -std=c++17 -O3 -shared -fPIC restrict.cpp -o restrict.so`. For membership use `python3 convert.py 000356` and `python3 convert.py 112256`. For coverage use `python3 projected.py CODE` for each key in em/coverage-orbits.json donors. The projection engine removes assigned pivots from existing archived derivations. Every emitted nontrivial proof checks both pivot orientations and the empty conclusion, then packs the exact program at depth six. No solver is involved.

For lint use a dedicated OMA checkout at 26b4f6bc54ca49aa93a9f51111849daac01d9519 named oma, stage em parents and reductions at reductions by basename, and initialize public.git as a bare Git repository. Run lint_groups.py with the membership root keys, then seal.py. For the coverage run stage.py and seal_cov.py GROUP when all children exist. Test exact cases from a complete package with `GROUP=even4_deliveryKEY bash check-leaves.sh check /path/to/dedicated-work`. Avoid active and accepted cases.

## Local evidence

tiny.log and packed.log concern local Lean 4.33.1 tests of the exact parent propositions, helper bodies and terminal proof bodies with Std in leaf_test.py. The first closes by units and the second exercises a nonempty packed program. Neither is an official OMA verdict. The four odd targets in oddmap.log are independent from this package. Their logged RUP live frontiers count derived clauses only. The C5 shared-root emitter parses Replay.Store, whereas these sources use Store4. Retaining the packed programs alone exceeds the single-file limit on all four targets. The log does not rule out other cuts.
