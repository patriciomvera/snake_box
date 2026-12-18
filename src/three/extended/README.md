# Three crossings, heavy side with 26 edges

Theorem `Q7Extend.total26_blocked` proves `SnakeCross3Completion.LowerTotalBlocked 26`.
The separate theorem `Q7Extend.three_of_24` uses the imported total-25 result and
requires only `LowerTotalBlocked 24` for the three-crossing case.

The interior heavy run has at least two edges. Delete its last vertex.
Cover25For26 routes every resulting support into the existing total-25 banks.
Restore26 proves that the deleted vertex must touch exactly one occupied
vertex, which has at most one neighbor in the shortened pair. Test26 checks
all 64 possible sites per listed support, in 16 pieces. The 39 candidate masks
include every extension. Transport26 checks exact affine images against 16
donors. Light26 uses the joint recurrence with a 22-edge light budget and no
rank lower bound. All ordered markings are covered, including singleton runs.
No classification of arbitrary 26-edge pairs is assumed.

Use Linux Lean 4.33.1 and provide the three archives in dependencies.sha256.
From this directory, run `bash verify.sh /path/to/bank source` to compile
this layer. In the separate checkpoint containing checked objects and logs,
run `bash verify.sh /path/to/bank import` for a fast import instead.
The source and import audits must match expected.txt.
