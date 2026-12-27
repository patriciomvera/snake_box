import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues4 := refs25 18 1 0x1a00001a1a0000001a1a1a1a1a1a1a1a1a11
theorem piece4 : Segment leftIds iso9 (grid leftK4 rightK) clues4 := by decide +kernel
#print axioms piece4
end Q6TwoAxis.Mid25.D9
