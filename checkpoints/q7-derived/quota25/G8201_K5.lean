import G8201_Start
namespace Q6TwoAxis.Mid25.D8201
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clues5 := refs25 396 16 0x8a80004bc00025e000127000089800042400020804040404040400008a80004bc00025e0001270000898000424000208060606060604
theorem piece5 : Segment leftIds iso8201 (grid leftK5 rightK0) clues5 := fromIndex treeOK (by decide +kernel)
#print axioms piece5
end Q6TwoAxis.Mid25.D8201
