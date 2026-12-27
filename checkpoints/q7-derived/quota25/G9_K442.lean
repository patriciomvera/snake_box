import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues442 := refs25 18 3 0x41c0002080c0c0c0c0c04
theorem piece442 : Segment leftIds iso9 (grid leftK442 rightK) clues442 := by decide +kernel
#print axioms piece442
end Q6TwoAxis.Mid25.D9
