import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues349 := refs25 18 1 0x20202020202020202012121212121212121211
theorem piece349 : Segment leftIds iso9 (grid leftK349 rightK) clues349 := by decide +kernel
#print axioms piece349
end Q6TwoAxis.Mid25.D9
