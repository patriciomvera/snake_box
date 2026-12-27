import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues174 := refs25 18 2 0x21018202020182018181808
theorem piece174 : Segment leftIds iso9 (grid leftK174 rightK) clues174 := by decide +kernel
#print axioms piece174
end Q6TwoAxis.Mid25.D9
