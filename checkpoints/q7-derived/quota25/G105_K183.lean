import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues183 := refs25 48 3 0x189038b0383818901818585858c87878e8785858c85854001a0a060616440624320606243206060616440e2c3a0e13
theorem piece183 : Segment leftIds iso105 (grid leftK183 rightK) clues183 := by decide +kernel
#print axioms piece183
end Q6TwoAxis.Mid25.D105
