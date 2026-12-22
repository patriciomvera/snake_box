import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues121 := refs25 18 1 0x2626261e1e1e261e1e26262626262626262611
theorem piece121 : Segment leftIds iso9 (grid leftK121 rightK) clues121 := by decide +kernel
#print axioms piece121
end Q6TwoAxis.Mid25.D9
