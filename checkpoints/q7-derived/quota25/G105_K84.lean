import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues84 := refs25 48 5 0x163646465646464656464646564606263606060616460606164619000082159585858d8585818000208565656565604
theorem piece84 : Segment leftIds iso105 (grid leftK84 rightK) clues84 := by decide +kernel
#print axioms piece84
end Q6TwoAxis.Mid25.D105
