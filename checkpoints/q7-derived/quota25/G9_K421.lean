import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues421 := refs25 18 3 0x41c000208242424242404
theorem piece421 : Segment leftIds iso9 (grid leftK421 rightK) clues421 := by decide +kernel
#print axioms piece421
end Q6TwoAxis.Mid25.D9
