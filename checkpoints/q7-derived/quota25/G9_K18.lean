import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues18 := refs25 18 1 0x202020202020202021a1a1a1a1a1a1a1a1a11
theorem piece18 : Segment leftIds iso9 (grid leftK18 rightK) clues18 := by decide +kernel
#print axioms piece18
end Q6TwoAxis.Mid25.D9
