import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues492 := refs25 18 1 0x1616161616161616162c2c2c2c2c2c2c2c2c11
theorem piece492 : Segment leftIds iso9 (grid leftK492 rightK) clues492 := by decide +kernel
#print axioms piece492
end Q6TwoAxis.Mid25.D9
