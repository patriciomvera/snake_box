import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues161 := refs25 18 1 0xe0e0e0e0e0e0e0e0e24242424242424242411
theorem piece161 : Segment leftIds iso9 (grid leftK161 rightK) clues161 := by decide +kernel
#print axioms piece161
end Q6TwoAxis.Mid25.D9
