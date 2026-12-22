import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues273 := refs25 18 1 0x28282828282828282810101010101010101011
theorem piece273 : Segment leftIds iso9 (grid leftK273 rightK) clues273 := by decide +kernel
#print axioms piece273
end Q6TwoAxis.Mid25.D9
