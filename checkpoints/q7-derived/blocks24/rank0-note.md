# Rank-zero kernel partition

The revised file at fabbec680eaa589d4c056be3beab0e587e12b834 uses one internal packet per frontier row. It reassembles all six slots with the original predicate. To check the local maximum-list example use band-profile/Region.lean and copy rank0-Piece2.lean to Piece2.lean there. Use the pinned Mathlib environment with the current directory on LEAN_PATH. Run lean -j1 -s65536 -o Region.olean Region.lean if needed and lean -j1 -s65536 Piece2.lean. This control has no independent ledger credit.
