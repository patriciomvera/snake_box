import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues18 := refs25 48 10 0x200010400000005414000208180000028288888006000006060606000002c000208222222222204
theorem piece18 : Segment leftIds iso105 (grid leftK18 rightK) clues18 := by decide +kernel
#print axioms piece18
end Q6TwoAxis.Mid25.D105
