import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues173 := refs25 48 8 0x262626010000410989802000509000083969693131693131316930240002085a5a5a5a5a04
theorem piece173 : Segment leftIds iso105 (grid leftK173 rightK) clues173 := by decide +kernel
#print axioms piece173
end Q6TwoAxis.Mid25.D105
