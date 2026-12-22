import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues424 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c0e0e0e0e0e0e0e0e0e11
theorem piece424 : Segment leftIds iso9 (grid leftK424 rightK) clues424 := by decide +kernel
#print axioms piece424
end Q6TwoAxis.Mid25.D9
