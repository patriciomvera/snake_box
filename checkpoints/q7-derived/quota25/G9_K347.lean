import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues347 := refs25 18 3 0x41c000208202020202004
theorem piece347 : Segment leftIds iso9 (grid leftK347 rightK) clues347 := by decide +kernel
#print axioms piece347
end Q6TwoAxis.Mid25.D9
