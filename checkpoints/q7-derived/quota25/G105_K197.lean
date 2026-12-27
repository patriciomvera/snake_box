import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues197 := refs25 48 3 0x383030b830b8303030b8303030300006080e0e1e4c0e2c3a0e0e2c3a0e0c0c4e1c2e0c0c382e0c0c380e0e0e2c0e2c1d
theorem piece197 : Segment leftIds iso105 (grid leftK197 rightK) clues197 := by decide +kernel
#print axioms piece197
end Q6TwoAxis.Mid25.D105
