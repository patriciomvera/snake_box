import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues200 := refs25 18 3 0x41c0002081c1c1c1c1c04
theorem piece200 : Segment leftIds iso9 (grid leftK200 rightK) clues200 := by decide +kernel
#print axioms piece200
end Q6TwoAxis.Mid25.D9
