import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues351 := refs25 18 2 0x21028282820282020202008
theorem piece351 : Segment leftIds iso9 (grid leftK351 rightK) clues351 := by decide +kernel
#print axioms piece351
end Q6TwoAxis.Mid25.D9
