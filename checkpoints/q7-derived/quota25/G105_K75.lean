import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues75 := refs25 48 8 0x2c2c008000410b0b0b0b0b008000509000083921212161212121601c000208484848484804
theorem piece75 : Segment leftIds iso105 (grid leftK75 rightK) clues75 := by decide +kernel
#print axioms piece75
end Q6TwoAxis.Mid25.D105
