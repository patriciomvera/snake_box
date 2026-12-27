import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues241 := refs25 18 1 0xe0e0e0e0e0e0e0e0e24242424242424242411
theorem piece241 : Segment leftIds iso9 (grid leftK241 rightK) clues241 := by decide +kernel
#print axioms piece241
end Q6TwoAxis.Mid25.D9
