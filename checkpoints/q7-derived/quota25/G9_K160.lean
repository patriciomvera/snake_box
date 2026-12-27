import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues160 := refs25 18 1 0xe0e0e0606060e06062424241c241c1c1c1c11
theorem piece160 : Segment leftIds iso9 (grid leftK160 rightK) clues160 := by decide +kernel
#print axioms piece160
end Q6TwoAxis.Mid25.D9
