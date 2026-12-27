import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues48 := refs25 48 9 0x1414143003000082050505050c01000020834341414141414060000820d0d0d0d0d010000a081414143414143406
theorem piece48 : Segment leftIds iso105 (grid leftK48 rightK) clues48 := by decide +kernel
#print axioms piece48
end Q6TwoAxis.Mid25.D105
