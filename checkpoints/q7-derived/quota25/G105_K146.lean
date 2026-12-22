import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues146 := refs25 48 7 0x9898040002080604042604260404042604040426262626261100008289090181818901818000208242424242404
theorem piece146 : Segment leftIds iso105 (grid leftK146 rightK) clues146 := by decide +kernel
#print axioms piece146
end Q6TwoAxis.Mid25.D105
