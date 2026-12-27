import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues50 := refs25 48 7 0x2410000208141430103010103010101030101010341010000082050c0500800060a1414143414143406
theorem piece50 : Segment leftIds iso105 (grid leftK50 rightK) clues50 := by decide +kernel
#print axioms piece50
end Q6TwoAxis.Mid25.D105
