import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues49 := refs25 48 9 0x2b0b1a1a0080004106868686868080005041a0a0a1a018000410000208141414141404
theorem piece49 : Segment leftIds iso105 (grid leftK49 rightK) clues49 := by decide +kernel
#print axioms piece49
end Q6TwoAxis.Mid25.D105
