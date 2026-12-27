import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues15 := refs25 18 1 0x606060606060606061e1e1e1e1e1e1e1e1e11
theorem piece15 : Segment leftIds iso9 (grid leftK15 rightK) clues15 := by decide +kernel
#print axioms piece15
end Q6TwoAxis.Mid25.D9
