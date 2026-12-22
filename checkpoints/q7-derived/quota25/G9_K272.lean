import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues272 := refs25 18 1 0x1012101010101212101212120a0a0a120a0a11
theorem piece272 : Segment leftIds iso9 (grid leftK272 rightK) clues272 := by decide +kernel
#print axioms piece272
end Q6TwoAxis.Mid25.D9
