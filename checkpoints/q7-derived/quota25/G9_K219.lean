import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues219 := refs25 18 2 0x2101c02020202021c1c0208
theorem piece219 : Segment leftIds iso9 (grid leftK219 rightK) clues219 := by decide +kernel
#print axioms piece219
end Q6TwoAxis.Mid25.D9
