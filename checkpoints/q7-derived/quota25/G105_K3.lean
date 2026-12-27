import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues3 := refs25 48 5 0x10000820404000000000001800020840504040405040404050404000100000001000000010000010101010101c
theorem piece3 : Segment leftIds iso105 (grid leftK3 rightK) clues3 := by decide +kernel
#print axioms piece3
end Q6TwoAxis.Mid25.D105
