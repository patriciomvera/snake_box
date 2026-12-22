import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues109 := refs25 48 7 0x17978040002085e5e5e5e5e040000830005c10000216365e36365e5e5e5e363636360b
theorem piece109 : Segment leftIds iso105 (grid leftK109 rightK) clues109 := by decide +kernel
#print axioms piece109
end Q6TwoAxis.Mid25.D105
