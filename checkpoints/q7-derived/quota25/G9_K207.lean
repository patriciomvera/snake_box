import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues207 := refs25 18 2 0x21006060618060618180608
theorem piece207 : Segment leftIds iso9 (grid leftK207 rightK) clues207 := by decide +kernel
#print axioms piece207
end Q6TwoAxis.Mid25.D9
