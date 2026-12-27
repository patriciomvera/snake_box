import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues465 := refs25 18 1 0xc0c0e0c0c0e0e0c0c1212120a0a0a120a0a11
theorem piece465 : Segment leftIds iso9 (grid leftK465 rightK) clues465 := by decide +kernel
#print axioms piece465
end Q6TwoAxis.Mid25.D9
