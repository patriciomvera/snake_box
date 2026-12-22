import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues183 := refs25 18 1 0x2c2c28282c282c28280e0e0e0606060e060611
theorem piece183 : Segment leftIds iso9 (grid leftK183 rightK) clues183 := by decide +kernel
#print axioms piece183
end Q6TwoAxis.Mid25.D9
