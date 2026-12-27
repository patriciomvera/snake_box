import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues102 := refs25 48 7 0x159580400020846465656565656060000821191919191810000a0a56404040564040405640404040504040405011
theorem piece102 : Segment leftIds iso105 (grid leftK102 rightK) clues102 := by decide +kernel
#print axioms piece102
end Q6TwoAxis.Mid25.D105
