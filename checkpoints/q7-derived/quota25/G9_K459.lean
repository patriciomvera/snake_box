import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues459 := refs25 18 1 0x1212120a0a0a120a0a2a2a2a2222222a222211
theorem piece459 : Segment leftIds iso9 (grid leftK459 rightK) clues459 := by decide +kernel
#print axioms piece459
end Q6TwoAxis.Mid25.D9
