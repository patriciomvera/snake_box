import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues262 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101010101010101011
theorem piece262 : Segment leftIds iso9 (grid leftK262 rightK) clues262 := by decide +kernel
#print axioms piece262
end Q6TwoAxis.Mid25.D9
