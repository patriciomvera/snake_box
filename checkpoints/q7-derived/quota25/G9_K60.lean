import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues60 := refs25 18 1 0xa200a1a1a000000002208081a0800000011
theorem piece60 : Segment leftIds iso9 (grid leftK60 rightK) clues60 := by decide +kernel
#print axioms piece60
end Q6TwoAxis.Mid25.D9
