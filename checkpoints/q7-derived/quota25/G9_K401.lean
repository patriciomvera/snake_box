import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues401 := refs25 18 2 0x2100e2c1616240e0e160e08
theorem piece401 : Segment leftIds iso9 (grid leftK401 rightK) clues401 := by decide +kernel
#print axioms piece401
end Q6TwoAxis.Mid25.D9
