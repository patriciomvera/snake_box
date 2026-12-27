import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues63 := refs25 18 3 0x41c000208202020202004
theorem piece63 : Segment leftIds iso9 (grid leftK63 rightK) clues63 := by decide +kernel
#print axioms piece63
end Q6TwoAxis.Mid25.D9
