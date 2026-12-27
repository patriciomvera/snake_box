import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues63 := refs25 48 7 0x41c00020e525244445244444452440900008211111494949494818000208444444444404
theorem piece63 : Segment leftIds iso105 (grid leftK63 rightK) clues63 := by decide +kernel
#print axioms piece63
end Q6TwoAxis.Mid25.D105
