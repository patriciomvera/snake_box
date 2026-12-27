import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues245 := refs25 18 3 0x41c0002081c1c1c1c1c04
theorem piece245 : Segment leftIds iso9 (grid leftK245 rightK) clues245 := by decide +kernel
#print axioms piece245
end Q6TwoAxis.Mid25.D9
