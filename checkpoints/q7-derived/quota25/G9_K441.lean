import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues441 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e0c1414140c140c0c0c11
theorem piece441 : Segment leftIds iso9 (grid leftK441 rightK) clues441 := by decide +kernel
#print axioms piece441
end Q6TwoAxis.Mid25.D9
