import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues486 := refs25 18 1 0x162416162416161624242c2c2c242c24242411
theorem piece486 : Segment leftIds iso9 (grid leftK486 rightK) clues486 := by decide +kernel
#print axioms piece486
end Q6TwoAxis.Mid25.D9
