import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues154 := refs25 18 1 0x22222222222222222202020202020202020211
theorem piece154 : Segment leftIds iso9 (grid leftK154 rightK) clues154 := by decide +kernel
#print axioms piece154
end Q6TwoAxis.Mid25.D9
