import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues334 := refs25 18 5 0x2a10010000820a800000208101010101004
theorem piece334 : Segment leftIds iso9 (grid leftK334 rightK) clues334 := by decide +kernel
#print axioms piece334
end Q6TwoAxis.Mid25.D9
