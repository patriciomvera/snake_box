import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues186 := refs25 18 1 0xa0a0a0a180a180a1818202020182018181811
theorem piece186 : Segment leftIds iso9 (grid leftK186 rightK) clues186 := by decide +kernel
#print axioms piece186
end Q6TwoAxis.Mid25.D9
