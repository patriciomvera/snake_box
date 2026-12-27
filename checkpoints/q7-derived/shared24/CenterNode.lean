import CenterPrefix
open SnakeCenter SPP SPL SnakePairPrunedFirst Center24Buckets SnakeCenterShort
set_option maxHeartbeats 800000000 in
set_option maxRecDepth 50000 in
theorem node0 : (endpoints l6 16 ⟨29,18446620054636462080,536899787,5⟩).all known24 = true := by decide +kernel
#print axioms node0
