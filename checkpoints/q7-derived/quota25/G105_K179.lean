import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues179 := refs25 48 3 0x78780400020816163e163e3e3e3e161616161a3e1a1a3e1a1a1a3e1a1a1a321a1a1a1a1a1a1a323232321e1e1e1e1e28
theorem piece179 : Segment leftIds iso105 (grid leftK179 rightK) clues179 := by decide +kernel
#print axioms piece179
end Q6TwoAxis.Mid25.D105
