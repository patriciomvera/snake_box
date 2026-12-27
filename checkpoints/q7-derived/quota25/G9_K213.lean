import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues213 := refs25 18 1 0x6060606060606060626262606060626060611
theorem piece213 : Segment leftIds iso9 (grid leftK213 rightK) clues213 := by decide +kernel
#print axioms piece213
end Q6TwoAxis.Mid25.D9
