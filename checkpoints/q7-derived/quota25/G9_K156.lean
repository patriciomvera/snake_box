import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues156 := refs25 18 1 0xe142e14240e0e240e02020202020202020211
theorem piece156 : Segment leftIds iso9 (grid leftK156 rightK) clues156 := by decide +kernel
#print axioms piece156
end Q6TwoAxis.Mid25.D9
