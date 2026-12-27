import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues337 := refs25 18 1 0x2020202020202020200a0a0a0a0a0a0a0a0a11
theorem piece337 : Segment leftIds iso9 (grid leftK337 rightK) clues337 := by decide +kernel
#print axioms piece337
end Q6TwoAxis.Mid25.D9
