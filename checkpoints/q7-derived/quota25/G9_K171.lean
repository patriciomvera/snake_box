import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues171 := refs25 18 2 0x21018202020182018181808
theorem piece171 : Segment leftIds iso9 (grid leftK171 rightK) clues171 := by decide +kernel
#print axioms piece171
end Q6TwoAxis.Mid25.D9
