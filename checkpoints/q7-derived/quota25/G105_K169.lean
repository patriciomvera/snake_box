import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues169 := refs25 48 6 0x22e2a2a0100008202828a8a8a8a8a8180002080a0a0a0a0a04
theorem piece169 : Segment leftIds iso105 (grid leftK169 rightK) clues169 := by decide +kernel
#print axioms piece169
end Q6TwoAxis.Mid25.D105
