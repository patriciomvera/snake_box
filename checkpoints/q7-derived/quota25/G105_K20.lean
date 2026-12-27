import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues20 := refs25 48 7 0xc000212000104111111110000000000040000424000208222222222204
theorem piece20 : Segment leftIds iso105 (grid leftK20 rightK) clues20 := by decide +kernel
#print axioms piece20
end Q6TwoAxis.Mid25.D105
