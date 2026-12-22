import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues439 := refs25 18 1 0x262e2e2e2626262e2616161616161616161611
theorem piece439 : Segment leftIds iso9 (grid leftK439 rightK) clues439 := by decide +kernel
#print axioms piece439
end Q6TwoAxis.Mid25.D9
