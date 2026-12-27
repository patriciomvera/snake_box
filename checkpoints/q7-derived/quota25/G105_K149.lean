import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues149 := refs25 48 6 0x707018189c385c1818705c1818701a00010b0001820e0e0e0e160e16018000208383838383804
theorem piece149 : Segment leftIds iso105 (grid leftK149 rightK) clues149 := by decide +kernel
#print axioms piece149
end Q6TwoAxis.Mid25.D105
