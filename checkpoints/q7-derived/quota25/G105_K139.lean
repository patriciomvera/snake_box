import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues139 := refs25 48 7 0x101010100c000212000104121212120202020202040000424000208242424242404
theorem piece139 : Segment leftIds iso105 (grid leftK139 rightK) clues139 := by decide +kernel
#print axioms piece139
end Q6TwoAxis.Mid25.D105
