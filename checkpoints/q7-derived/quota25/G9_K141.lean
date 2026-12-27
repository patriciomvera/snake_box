import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues141 := refs25 18 2 0x210040400001e1a04000008
theorem piece141 : Segment leftIds iso9 (grid leftK141 rightK) clues141 := by decide +kernel
#print axioms piece141
end Q6TwoAxis.Mid25.D9
