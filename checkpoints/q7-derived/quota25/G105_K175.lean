import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues175 := refs25 48 5 0x1e1e0e0e1e0e0e0e1e0e0e0e1e0e44445244444452444444524419000082038387878787878180002080e0e0e0e0e04
theorem piece175 : Segment leftIds iso105 (grid leftK175 rightK) clues175 := by decide +kernel
#print axioms piece175
end Q6TwoAxis.Mid25.D105
