import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues75 := refs25 18 1 0x1a00001a1a000000161216122c2816121211
theorem piece75 : Segment leftIds iso9 (grid leftK75 rightK) clues75 := by decide +kernel
#print axioms piece75
end Q6TwoAxis.Mid25.D9
