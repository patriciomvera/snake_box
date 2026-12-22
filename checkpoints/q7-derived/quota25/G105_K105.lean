import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues105 := refs25 48 4 0x2820c848484848c8484848c8484860e06060e0606060e0606060b0b0b130b0b13078000a081c1c1c3c1c1c3c06
theorem piece105 : Segment leftIds iso105 (grid leftK105 rightK) clues105 := by decide +kernel
#print axioms piece105
end Q6TwoAxis.Mid25.D105
