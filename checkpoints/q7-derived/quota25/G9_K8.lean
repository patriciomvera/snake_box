import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues8 := refs25 18 1 0x18181818181818181802020202020202020211
theorem piece8 : Segment leftIds iso9 (grid leftK8 rightK) clues8 := by decide +kernel
#print axioms piece8
end Q6TwoAxis.Mid25.D9
