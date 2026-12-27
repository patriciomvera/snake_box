import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues495 := refs25 18 1 0xc0c0e0406060404040e0e0e0e0e0e0e0e0e11
theorem piece495 : Segment leftIds iso9 (grid leftK495 rightK) clues495 := by decide +kernel
#print axioms piece495
end Q6TwoAxis.Mid25.D9
