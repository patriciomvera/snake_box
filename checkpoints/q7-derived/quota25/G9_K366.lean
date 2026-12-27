import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues366 := refs25 18 2 0x2101212120a0a0a120a0a08
theorem piece366 : Segment leftIds iso9 (grid leftK366 rightK) clues366 := by decide +kernel
#print axioms piece366
end Q6TwoAxis.Mid25.D9
