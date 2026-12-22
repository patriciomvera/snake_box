import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues293 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e08080808080808080811
theorem piece293 : Segment leftIds iso9 (grid leftK293 rightK) clues293 := by decide +kernel
#print axioms piece293
end Q6TwoAxis.Mid25.D9
