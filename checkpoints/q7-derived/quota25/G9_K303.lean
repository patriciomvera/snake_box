import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues303 := refs25 18 1 0x2222222222222222222a2a2a2222222a222211
theorem piece303 : Segment leftIds iso9 (grid leftK303 rightK) clues303 := by decide +kernel
#print axioms piece303
end Q6TwoAxis.Mid25.D9
