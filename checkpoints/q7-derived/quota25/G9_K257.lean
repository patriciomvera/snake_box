import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues257 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a20202020202020202011
theorem piece257 : Segment leftIds iso9 (grid leftK257 rightK) clues257 := by decide +kernel
#print axioms piece257
end Q6TwoAxis.Mid25.D9
