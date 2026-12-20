# Q7 minimum-axis checkpoint

Partial local verification on Linux Lean 4.33.1. The R2 declarations are pinned to b09378625f658f3d53d54a525751954c09d788f9. The R2 source blob is 62b2449cfdae13a164b4ca4815c8403d1dc67cb0. The private integration checkpoint is 39e187382bcb8be8940e4baac2c10f7e9f85af6b. This export includes shareable Lean sources, hashes and replay instructions. All child identifiers are provisional.

| Result | Evidence and scope |
|---|---|
| R2.H1, axis minimum 2–4 | LowClosed proved the exact child without hypotheses using the three private exclusion banks and the pinned definition slice. The local statement guard and axiom audit passed. |
| R2.H2, axis minimum 5–7 | AxisAdapter.high proved the conditional adapter. HighApplication still requires the combined native import. |
| C4 ordered geometry 123457 | One complete standalone resolution proof and two checked coordinate permutations exclude [0,53,38,56], [0,37,54,56] and [0,41,50,60] for every compatible budget. |
| C4 source-only complement | reducedFour has the remaining projected tuples as an explicit premise. |
| Upstream H₂ | Open. No official verification or child submission is claimed. |

## Portable C4 replay

Run from this directory with the pinned Lean toolchain active.

    sha256sum --quiet -c SHA256SUMS
    bash c4/check.sh

This works from source without a private cache, Mathlib, a solver, or the large crossing banks. Spec contains the draft minimum-four proposition and the upstream guard. RowCut splits it into the three tuples and the complement. Group supplies the geometry, witness-to-model implication and all 11,587 resolution steps. RowApplication checks the exact first premise and retains only the complement. The expected axioms for both OMA.solution and reducedFour are propext, Classical.choice and Quot.sound.

## Integration

The axis directory is a separate Lean environment. Its OMA.solution denotes the entire 2–4 child. Never import both OMA.solution declarations in a single file. The full local banks and the slices are separate private inputs. The manifest directory records their pins and archive hashes, not their contents. To inspect the sealed low result in the restored integration tree, run bash units/native/validate.sh from integration-4e7/lts-counts.

For 5–7 use the existing expand.py from the parent directory on persistent native Linux with the verified inputs. Set BANK to the absolute expanded bank path, R2 to the absolute restored lts-counts path, then run bash axis/check-high.sh. The high application is staged and has no joint verdict yet. The reductions directory contains local drafts. Acceptance of the individual checked reductions does not establish their premises.
