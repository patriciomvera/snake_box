import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues447 := refs25 18 1 0x262e2e2e2626262e262e2e2e2e2e2e2e2e2e11
theorem piece447 : Segment leftIds iso9 (grid leftK447 rightK) clues447 := by decide +kernel
#print axioms piece447
end Q6TwoAxis.Mid25.D9
