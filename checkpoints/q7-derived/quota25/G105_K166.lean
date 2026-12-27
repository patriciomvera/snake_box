import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues166 := refs25 48 3 0x38000006080838280848180808481808080e0e1e4c0e2c3a0e0e2c3a0e0404461426040430260404300e0e0e2c0e2c29
theorem piece166 : Segment leftIds iso105 (grid leftK166 rightK) clues166 := by decide +kernel
#print axioms piece166
end Q6TwoAxis.Mid25.D105
