import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues104 := refs25 18 1 0x404040404040404041e1e1e1e1e1e1e1e1e11
theorem piece104 : Segment leftIds iso9 (grid leftK104 rightK) clues104 := by decide +kernel
#print axioms piece104
end Q6TwoAxis.Mid25.D9
