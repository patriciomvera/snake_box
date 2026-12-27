import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues184 := refs25 18 1 0xe12160a06020e0a0216121612161216121211
theorem piece184 : Segment leftIds iso9 (grid leftK184 rightK) clues184 := by decide +kernel
#print axioms piece184
end Q6TwoAxis.Mid25.D9
