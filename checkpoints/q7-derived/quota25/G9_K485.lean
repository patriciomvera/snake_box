import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues485 := refs25 18 1 0x242c2c2c242c2424242c2c2c2c2c2c2c2c2c11
theorem piece485 : Segment leftIds iso9 (grid leftK485 rightK) clues485 := by decide +kernel
#print axioms piece485
end Q6TwoAxis.Mid25.D9
