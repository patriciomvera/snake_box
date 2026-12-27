import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues298 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101010101010101011
theorem piece298 : Segment leftIds iso9 (grid leftK298 rightK) clues298 := by decide +kernel
#print axioms piece298
end Q6TwoAxis.Mid25.D9
