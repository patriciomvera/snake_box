import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues81 := refs25 18 1 0xa0a0a0a0a0a0a0a0a20202020202020202011
theorem piece81 : Segment leftIds iso9 (grid leftK81 rightK) clues81 := by decide +kernel
#print axioms piece81
end Q6TwoAxis.Mid25.D9
