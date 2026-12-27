import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues158 := refs25 18 1 0x2e2a2e2a2e2a2e2a2a14141010141014101011
theorem piece158 : Segment leftIds iso9 (grid leftK158 rightK) clues158 := by decide +kernel
#print axioms piece158
end Q6TwoAxis.Mid25.D9
