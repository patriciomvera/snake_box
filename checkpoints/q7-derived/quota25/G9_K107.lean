import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues107 := refs25 18 3 0x41c0002081e1e1e1e1e04
theorem piece107 : Segment leftIds iso9 (grid leftK107 rightK) clues107 := by decide +kernel
#print axioms piece107
end Q6TwoAxis.Mid25.D9
