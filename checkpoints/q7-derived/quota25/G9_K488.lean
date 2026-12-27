import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues488 := refs25 18 1 0xe2c0e2c2c0e0e0e0e16161616161616161611
theorem piece488 : Segment leftIds iso9 (grid leftK488 rightK) clues488 := by decide +kernel
#print axioms piece488
end Q6TwoAxis.Mid25.D9
