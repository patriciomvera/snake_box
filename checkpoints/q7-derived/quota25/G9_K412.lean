import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues412 := refs25 18 1 0xc0c0c0c0c0c0c0c0c242c2c2c242c24242411
theorem piece412 : Segment leftIds iso9 (grid leftK412 rightK) clues412 := by decide +kernel
#print axioms piece412
end Q6TwoAxis.Mid25.D9
