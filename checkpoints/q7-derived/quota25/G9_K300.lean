import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues300 := refs25 18 1 0x10101010101010101022222222222222222211
theorem piece300 : Segment leftIds iso9 (grid leftK300 rightK) clues300 := by decide +kernel
#print axioms piece300
end Q6TwoAxis.Mid25.D9
