import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues0 := refs25 18 3 0x28202008080000001c000208000000000004
theorem piece0 : Segment leftIds iso9 (grid leftK0 rightK) clues0 := by decide +kernel
#print axioms piece0
end Q6TwoAxis.Mid25.D9
