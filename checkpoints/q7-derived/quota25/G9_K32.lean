import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues32 := refs25 18 1 0x4020000060204000006020602060206020211
theorem piece32 : Segment leftIds iso9 (grid leftK32 rightK) clues32 := by decide +kernel
#print axioms piece32
end Q6TwoAxis.Mid25.D9
