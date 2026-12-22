import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues301 := refs25 18 1 0x2222222222222222222a2a2a2222222a222211
theorem piece301 : Segment leftIds iso9 (grid leftK301 rightK) clues301 := by decide +kernel
#print axioms piece301
end Q6TwoAxis.Mid25.D9
