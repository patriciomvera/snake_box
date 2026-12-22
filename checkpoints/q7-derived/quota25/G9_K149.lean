import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues149 := refs25 18 1 0x1818181818181818181c1c1c1c1c1c1c1c1c11
theorem piece149 : Segment leftIds iso9 (grid leftK149 rightK) clues149 := by decide +kernel
#print axioms piece149
end Q6TwoAxis.Mid25.D9
