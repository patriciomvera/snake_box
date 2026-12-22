import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues394 := refs25 18 1 0x28282828282828282812122812282812121211
theorem piece394 : Segment leftIds iso9 (grid leftK394 rightK) clues394 := by decide +kernel
#print axioms piece394
end Q6TwoAxis.Mid25.D9
