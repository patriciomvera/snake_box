import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues12 := refs25 18 1 0x6000000060600000004040000040004000011
theorem piece12 : Segment leftIds iso9 (grid leftK12 rightK) clues12 := by decide +kernel
#print axioms piece12
end Q6TwoAxis.Mid25.D9
