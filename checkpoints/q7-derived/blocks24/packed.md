# Packed neighbor table

The kernel checks each of the 64 entries. In the local controls the table replaces repeated array indexing. Compare2 checks the same rank-zero e147 result as rank0-Piece2. SpeedD checks the same nine rank-window nodes as Look and SpeedB. UseD verifies the conditional rank-window assembly. Windows2 verifies the internal rank-twelve join with this table. Measurements are not official verdicts.

Copy the Lean files from this directory into band-profile alongside Region, Slice3, Main3 and Test32. In the same pinned environment use LEAN_PATH including this directory and LEAN_NUM_THREADS=1. Run lean -j1 -s65536 -o NAME.olean NAME.lean in order for Region, Main3, Slice3, Test32, BandD, Compare2, SpeedD, UseD and Windows2. Reuse objects when available.
