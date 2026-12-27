# Single pending positive indexed occupancy case

Exact v3 candidate from 6eada4894dd2b9f3103cb8c1c8f53f3da41aa2a6. Run only after the six direct siblings, and skip if already accepted or active. This case has zero replay steps. It exercises one positive indexed occupancy conversion at column 7. No checker result is claimed.

From this directory with the already warm pinned FC under WORK/FC, use

    GROUP=square5_delivery313121112111 bash check-leaves.sh check "$WORK"

The original runner, validator, pins, source and all proposed ancestors are unchanged. The native worker can select the same group from cases.json in its existing checker. Consult ancestry.tsv for every direct and transitive prerequisite. A registered ancestor name records source identity only. Reuse verified receipts for the identical file path, target, digest, ancestry and checker pin. No ancestor is separately queued by this package.
