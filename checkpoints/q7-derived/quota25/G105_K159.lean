import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues159 := refs25 48 9 0x585858020000821616161600c00020e0001072c2727272c0200004100002084e4e4e4e4e04
theorem piece159 : Segment leftIds iso105 (grid leftK159 rightK) clues159 := by decide +kernel
#print axioms piece159
end Q6TwoAxis.Mid25.D105
