import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues197 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c24242424242424242411
theorem piece197 : Segment leftIds iso9 (grid leftK197 rightK) clues197 := by decide +kernel
#print axioms piece197
end Q6TwoAxis.Mid25.D9
