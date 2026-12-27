import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues281 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101010101010101011
theorem piece281 : Segment leftIds iso9 (grid leftK281 rightK) clues281 := by decide +kernel
#print axioms piece281
end Q6TwoAxis.Mid25.D9
