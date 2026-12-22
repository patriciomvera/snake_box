import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues212 := refs25 18 3 0x4100002080c0c0c060606060607
theorem piece212 : Segment leftIds iso9 (grid leftK212 rightK) clues212 := by decide +kernel
#print axioms piece212
end Q6TwoAxis.Mid25.D9
