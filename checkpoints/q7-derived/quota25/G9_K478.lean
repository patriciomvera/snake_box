import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues478 := refs25 18 1 0x1414261414142614262e2e2e2e2e2e2e2e2e11
theorem piece478 : Segment leftIds iso9 (grid leftK478 rightK) clues478 := by decide +kernel
#print axioms piece478
end Q6TwoAxis.Mid25.D9
