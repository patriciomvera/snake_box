import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues182 := refs25 18 1 0x2424241c241c1c1c1c020a200a0202180a0211
theorem piece182 : Segment leftIds iso9 (grid leftK182 rightK) clues182 := by decide +kernel
#print axioms piece182
end Q6TwoAxis.Mid25.D9
