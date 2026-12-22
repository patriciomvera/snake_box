import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues230 := refs25 18 1 0x2626262626262626261c1c1c1c1c1c1c1c1c11
theorem piece230 : Segment leftIds iso9 (grid leftK230 rightK) clues230 := by decide +kernel
#print axioms piece230
end Q6TwoAxis.Mid25.D9
