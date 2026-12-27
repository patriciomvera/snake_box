import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues330 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a10101008100808080811
theorem piece330 : Segment leftIds iso9 (grid leftK330 rightK) clues330 := by decide +kernel
#print axioms piece330
end Q6TwoAxis.Mid25.D9
