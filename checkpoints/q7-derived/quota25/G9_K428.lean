import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues428 := refs25 18 2 0xe0a0404040404040404040e0e0e0b
theorem piece428 : Segment leftIds iso9 (grid leftK428 rightK) clues428 := by decide +kernel
#print axioms piece428
end Q6TwoAxis.Mid25.D9
