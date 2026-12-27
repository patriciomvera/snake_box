import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues287 := refs25 18 3 0x41c000208080808080804
theorem piece287 : Segment leftIds iso9 (grid leftK287 rightK) clues287 := by decide +kernel
#print axioms piece287
end Q6TwoAxis.Mid25.D9
