import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues280 := refs25 18 1 0x2e1010102e102e101014141010141014101011
theorem piece280 : Segment leftIds iso9 (grid leftK280 rightK) clues280 := by decide +kernel
#print axioms piece280
end Q6TwoAxis.Mid25.D9
