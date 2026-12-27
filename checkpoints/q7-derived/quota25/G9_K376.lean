import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues376 := refs25 18 1 0x2e2e2e2e2e2e2e2e2e28282828282828282811
theorem piece376 : Segment leftIds iso9 (grid leftK376 rightK) clues376 := by decide +kernel
#print axioms piece376
end Q6TwoAxis.Mid25.D9
