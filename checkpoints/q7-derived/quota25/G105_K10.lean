import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues10 := refs25 48 4 0xc85909080400020812020202120202021202020242222222224222222242222242424242421c
theorem piece10 : Segment leftIds iso105 (grid leftK10 rightK) clues10 := by decide +kernel
#print axioms piece10
end Q6TwoAxis.Mid25.D105
