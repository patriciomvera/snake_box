import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues479 := refs25 18 1 0x262e2e2e2626262e2614142614141426142611
theorem piece479 : Segment leftIds iso9 (grid leftK479 rightK) clues479 := by decide +kernel
#print axioms piece479
end Q6TwoAxis.Mid25.D9
