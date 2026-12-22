import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues215 := refs25 18 3 0x410000208242424060606060607
theorem piece215 : Segment leftIds iso9 (grid leftK215 rightK) clues215 := by decide +kernel
#print axioms piece215
end Q6TwoAxis.Mid25.D9
