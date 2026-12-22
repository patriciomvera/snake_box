import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues119 := refs25 18 1 0xc0c0c040c040404040c0c0c0c0c0c0c0c0c11
theorem piece119 : Segment leftIds iso9 (grid leftK119 rightK) clues119 := by decide +kernel
#print axioms piece119
end Q6TwoAxis.Mid25.D9
