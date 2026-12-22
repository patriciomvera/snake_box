import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues379 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c16161616161616161611
theorem piece379 : Segment leftIds iso9 (grid leftK379 rightK) clues379 := by decide +kernel
#print axioms piece379
end Q6TwoAxis.Mid25.D9
