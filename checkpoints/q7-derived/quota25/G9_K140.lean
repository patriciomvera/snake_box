import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues140 := refs25 18 3 0x41c0002081e1e1e1e1e04
theorem piece140 : Segment leftIds iso9 (grid leftK140 rightK) clues140 := by decide +kernel
#print axioms piece140
end Q6TwoAxis.Mid25.D9
