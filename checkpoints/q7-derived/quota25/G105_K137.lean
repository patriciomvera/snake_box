import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues137 := refs25 48 6 0x80808080600010b0e0e0e0e0e0200004100002082424244c4c4c4c4c24242424040404040410
theorem piece137 : Segment leftIds iso105 (grid leftK137 rightK) clues137 := by decide +kernel
#print axioms piece137
end Q6TwoAxis.Mid25.D105
