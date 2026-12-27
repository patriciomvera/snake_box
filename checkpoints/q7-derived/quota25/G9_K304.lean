import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues304 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a22222222222222222211
theorem piece304 : Segment leftIds iso9 (grid leftK304 rightK) clues304 := by decide +kernel
#print axioms piece304
end Q6TwoAxis.Mid25.D9
