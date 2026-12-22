import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues405 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a020a0a0a0202020a0211
theorem piece405 : Segment leftIds iso9 (grid leftK405 rightK) clues405 := by decide +kernel
#print axioms piece405
end Q6TwoAxis.Mid25.D9
