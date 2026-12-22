import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues188 := refs25 18 1 0x20a0a0a0202020a0202202020020202020211
theorem piece188 : Segment leftIds iso9 (grid leftK188 rightK) clues188 := by decide +kernel
#print axioms piece188
end Q6TwoAxis.Mid25.D9
