import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues498 := refs25 18 1 0x1616161616161616162e2e2e2e2e2e2e2e2e11
theorem piece498 : Segment leftIds iso9 (grid leftK498 rightK) clues498 := by decide +kernel
#print axioms piece498
end Q6TwoAxis.Mid25.D9
