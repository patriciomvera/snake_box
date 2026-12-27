import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues2 := refs25 18 1 0x61a0000061a1c000011
theorem piece2 : Segment leftIds iso9 (grid leftK2 rightK) clues2 := by decide +kernel
#print axioms piece2
end Q6TwoAxis.Mid25.D9
