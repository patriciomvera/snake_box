import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues218 := refs25 18 1 0x202020202020202021c1c1c1c1c1c1c1c1c11
theorem piece218 : Segment leftIds iso9 (grid leftK218 rightK) clues218 := by decide +kernel
#print axioms piece218
end Q6TwoAxis.Mid25.D9
