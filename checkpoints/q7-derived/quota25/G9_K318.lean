import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues318 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c162c16162c2c16161611
theorem piece318 : Segment leftIds iso9 (grid leftK318 rightK) clues318 := by decide +kernel
#print axioms piece318
end Q6TwoAxis.Mid25.D9
