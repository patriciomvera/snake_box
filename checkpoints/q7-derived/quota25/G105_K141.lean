import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues141 := refs25 48 7 0x414000208060626264e264e4e4e4e26262626260e0002828787818187818140002081e1e1e1e1e04
theorem piece141 : Segment leftIds iso105 (grid leftK141 rightK) clues141 := by decide +kernel
#print axioms piece141
end Q6TwoAxis.Mid25.D105
