import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues128 := refs25 18 3 0x41c0002080e0e0e0e0e04
theorem piece128 : Segment leftIds iso9 (grid leftK128 rightK) clues128 := by decide +kernel
#print axioms piece128
end Q6TwoAxis.Mid25.D9
