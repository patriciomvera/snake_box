import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues357 := refs25 18 1 0x1612161216121612122c1212122c122c121211
theorem piece357 : Segment leftIds iso9 (grid leftK357 rightK) clues357 := by decide +kernel
#print axioms piece357
end Q6TwoAxis.Mid25.D9
