import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues336 := refs25 18 1 0x20202020202020202012122812282812121211
theorem piece336 : Segment leftIds iso9 (grid leftK336 rightK) clues336 := by decide +kernel
#print axioms piece336
end Q6TwoAxis.Mid25.D9
