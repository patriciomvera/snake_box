import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues145 := refs25 48 9 0x40401000182010109810981000321626260100008201010989898989818000208040404040404
theorem piece145 : Segment leftIds iso105 (grid leftK145 rightK) clues145 := by decide +kernel
#print axioms piece145
end Q6TwoAxis.Mid25.D105
