import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues309 := refs25 18 1 0x14142e1414142e2e142e2e2e2e2e2e2e2e2e11
theorem piece309 : Segment leftIds iso9 (grid leftK309 rightK) clues309 := by decide +kernel
#print axioms piece309
end Q6TwoAxis.Mid25.D9
