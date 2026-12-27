import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues382 := refs25 18 1 0x161216122c2816121216161616161616161611
theorem piece382 : Segment leftIds iso9 (grid leftK382 rightK) clues382 := by decide +kernel
#print axioms piece382
end Q6TwoAxis.Mid25.D9
