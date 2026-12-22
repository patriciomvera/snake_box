import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues152 := refs25 48 7 0x2020040002082828080808080806000082070702020a020a0202020a0202020a0a0a0a0a0480002081c1c1c1c1c04
theorem piece152 : Segment leftIds iso105 (grid leftK152 rightK) clues152 := by decide +kernel
#print axioms piece152
end Q6TwoAxis.Mid25.D105
