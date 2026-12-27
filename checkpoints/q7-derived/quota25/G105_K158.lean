import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues158 := refs25 48 9 0x2505000b8380004105c0000070500008216160b8b938b8b818000208585858585804
theorem piece158 : Segment leftIds iso105 (grid leftK158 rightK) clues158 := by decide +kernel
#print axioms piece158
end Q6TwoAxis.Mid25.D105
