import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues407 := refs25 18 1 0x20202020202020202008080808080808080811
theorem piece407 : Segment leftIds iso9 (grid leftK407 rightK) clues407 := by decide +kernel
#print axioms piece407
end Q6TwoAxis.Mid25.D9
