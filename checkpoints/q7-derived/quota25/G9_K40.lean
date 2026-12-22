import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues40 := refs25 18 1 0x8080808080808080800000000000000000011
theorem piece40 : Segment leftIds iso9 (grid leftK40 rightK) clues40 := by decide +kernel
#print axioms piece40
end Q6TwoAxis.Mid25.D9
