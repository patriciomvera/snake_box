# Three crossings, total 24

Roll336 verifies 336 of the 348 indexed packet proofs. All 12 entries
in pending.txt still require exclusion at this seal. Every donor is
available. None of these pending slots gets credit for a partial scan.

Run the same verification as for roll326, replacing the script path with
`src/three/roll336/verify.sh`. The additional archive needed here is
Q7-C3-Roll336.tar.xz, pinned in dependencies.sha256. The previous Roll326
archive is unnecessary. Unchanged public sources are shared across the
sibling directories. Source mode rebuilds this layer from those files.

With EXTENDED26 set as in the roll326 instructions, the verifier also
checks Join336, which reduces the three-crossing case to the 12 packet
proofs. Stage336 is a separate conditional test using BoardTarget.
See ../../assembly for the scope of that test.
