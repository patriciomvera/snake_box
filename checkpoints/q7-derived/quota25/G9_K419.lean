import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues419 := refs25 18 1 0xc1414140c140c0c0c2e2e2e2e2e2e2e2e2e11
theorem piece419 : Segment leftIds iso9 (grid leftK419 rightK) clues419 := by decide +kernel
#print axioms piece419
end Q6TwoAxis.Mid25.D9
