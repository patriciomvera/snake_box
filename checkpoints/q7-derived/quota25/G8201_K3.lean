import G8201_Start
namespace Q6TwoAxis.Mid25.D8201
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clues3 := refs25 396 16 0x8a80004bc00025e000127000089800042400020800000000000400008a80004bc00025e0001270000898000424000208020202020204
theorem piece3 : Segment leftIds iso8201 (grid leftK3 rightK0) clues3 := fromIndex treeOK (by decide +kernel)
#print axioms piece3
end Q6TwoAxis.Mid25.D8201
