import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues315 := refs25 18 3 0xb8a84008000e0a14141010141014101008
theorem piece315 : Segment leftIds iso9 (grid leftK315 rightK) clues315 := by decide +kernel
#print axioms piece315
end Q6TwoAxis.Mid25.D9
