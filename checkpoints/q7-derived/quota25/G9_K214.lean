import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues214 := refs25 18 1 0x1c1c1c1c1c1c1c1c1c06060606060606060611
theorem piece214 : Segment leftIds iso9 (grid leftK214 rightK) clues214 := by decide +kernel
#print axioms piece214
end Q6TwoAxis.Mid25.D9
