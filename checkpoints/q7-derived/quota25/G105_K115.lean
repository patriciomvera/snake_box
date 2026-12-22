import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues115 := refs25 48 8 0x18858001410642c2c64060001040000820c8c8585858585818000208323232323204
theorem piece115 : Segment leftIds iso105 (grid leftK115 rightK) clues115 := by decide +kernel
#print axioms piece115
end Q6TwoAxis.Mid25.D105
