import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues255 := refs25 18 3 0x202020080002081010100810080808080809
theorem piece255 : Segment leftIds iso9 (grid leftK255 rightK) clues255 := by decide +kernel
#print axioms piece255
end Q6TwoAxis.Mid25.D9
