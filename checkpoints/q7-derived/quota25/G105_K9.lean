import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues9 := refs25 48 5 0x20000008288889490909094909090949090909088888888908888889088888080808880878000208222222222204
theorem piece9 : Segment leftIds iso105 (grid leftK9 rightK) clues9 := by decide +kernel
#print axioms piece9
end Q6TwoAxis.Mid25.D105
