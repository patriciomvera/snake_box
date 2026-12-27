import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues477 := refs25 18 3 0x30b8b83030b830301c0002080c0c0c0c0c04
theorem piece477 : Segment leftIds iso9 (grid leftK477 rightK) clues477 := by decide +kernel
#print axioms piece477
end Q6TwoAxis.Mid25.D9
