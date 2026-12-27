import G8201_Start
namespace Q6TwoAxis.Mid25.D8201
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clues1 := refs25 396 24 0x89000049c00022600010900008200000000000100002240001270000898000424000208040404040404000089000049c00022600010900008200808080808100002240001270000898000424000208060606060604
theorem piece1 : Segment leftIds iso8201 (grid leftK1 rightK0) clues1 := fromIndex treeOK (by decide +kernel)
#print axioms piece1
end Q6TwoAxis.Mid25.D8201
