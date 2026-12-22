import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues435 := refs25 18 1 0x10101010101010101006000000060600000011
theorem piece435 : Segment leftIds iso9 (grid leftK435 rightK) clues435 := by decide +kernel
#print axioms piece435
end Q6TwoAxis.Mid25.D9
