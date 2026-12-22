import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues102 := refs25 18 3 0x78000002080c0c0c0c0c1e0c1e1e1e1e1e0b
theorem piece102 : Segment leftIds iso9 (grid leftK102 rightK) clues102 := by decide +kernel
#print axioms piece102
end Q6TwoAxis.Mid25.D9
