import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues180 := refs25 18 1 0x20202020202020202002020202020202020211
theorem piece180 : Segment leftIds iso9 (grid leftK180 rightK) clues180 := by decide +kernel
#print axioms piece180
end Q6TwoAxis.Mid25.D9
