import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues263 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101010101010101011
theorem piece263 : Segment leftIds iso9 (grid leftK263 rightK) clues263 := by decide +kernel
#print axioms piece263
end Q6TwoAxis.Mid25.D9
