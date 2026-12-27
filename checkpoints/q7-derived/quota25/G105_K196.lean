import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues196 := refs25 48 4 0x2820b8b03030303030b0303030b03069202828f82828a0f82828a0787878e87878e87c0006080e2e0e0e0e0e05
theorem piece196 : Segment leftIds iso105 (grid leftK196 rightK) clues196 := by decide +kernel
#print axioms piece196
end Q6TwoAxis.Mid25.D105
