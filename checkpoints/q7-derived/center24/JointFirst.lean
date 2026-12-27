import CenterJoint
open SnakeCenter SPP SPL SnakePairPrunedFirst Center24Buckets SnakeCenterShort
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem armTest : Joint24.verify 29060438523151499 10 = true := by decide +kernel
#print axioms armTest
