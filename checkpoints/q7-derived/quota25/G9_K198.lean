import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues198 := refs25 18 1 0xc0c0c0c0c1c1c1c1c06060606060606060611
theorem piece198 : Segment leftIds iso9 (grid leftK198 rightK) clues198 := by decide +kernel
#print axioms piece198
end Q6TwoAxis.Mid25.D9
