import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues270 := refs25 18 1 0x10101010101010101028282820282020202011
theorem piece270 : Segment leftIds iso9 (grid leftK270 rightK) clues270 := by decide +kernel
#print axioms piece270
end Q6TwoAxis.Mid25.D9
