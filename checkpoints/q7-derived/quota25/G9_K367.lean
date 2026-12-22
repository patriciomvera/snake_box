import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues367 := refs25 18 1 0x2c2c2c2c2c2c2c2c2c0a0a0a0a0a0a0a0a0a11
theorem piece367 : Segment leftIds iso9 (grid leftK367 rightK) clues367 := by decide +kernel
#print axioms piece367
end Q6TwoAxis.Mid25.D9
