import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues395 := refs25 18 1 0xc1416140c0e0e0c0c12121212121212121211
theorem piece395 : Segment leftIds iso9 (grid leftK395 rightK) clues395 := by decide +kernel
#print axioms piece395
end Q6TwoAxis.Mid25.D9
