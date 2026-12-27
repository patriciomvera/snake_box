import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues277 := refs25 18 1 0x8080808080808080822222222222222222211
theorem piece277 : Segment leftIds iso9 (grid leftK277 rightK) clues277 := by decide +kernel
#print axioms piece277
end Q6TwoAxis.Mid25.D9
