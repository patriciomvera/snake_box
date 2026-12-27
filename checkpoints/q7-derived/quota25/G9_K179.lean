import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues179 := refs25 18 1 0x1818181818181818180e2c1616240e0e160e11
theorem piece179 : Segment leftIds iso9 (grid leftK179 rightK) clues179 := by decide +kernel
#print axioms piece179
end Q6TwoAxis.Mid25.D9
