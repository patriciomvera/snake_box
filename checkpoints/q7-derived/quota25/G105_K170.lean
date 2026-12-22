import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues170 := refs25 48 10 0x1400000304050505150515028008c18002e0a4c000000821313131313010000a082c2c2c4c2c2c4c06
theorem piece170 : Segment leftIds iso105 (grid leftK170 rightK) clues170 := by decide +kernel
#print axioms piece170
end Q6TwoAxis.Mid25.D105
