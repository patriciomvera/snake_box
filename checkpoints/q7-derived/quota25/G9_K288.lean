import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues288 := refs25 18 3 0x202020080002081010100810080808080809
theorem piece288 : Segment leftIds iso9 (grid leftK288 rightK) clues288 := by decide +kernel
#print axioms piece288
end Q6TwoAxis.Mid25.D9
