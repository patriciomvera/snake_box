import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues103 := refs25 18 1 0x1e1e1e1e1e1e1e1e1e2626261e1e1e261e1e11
theorem piece103 : Segment leftIds iso9 (grid leftK103 rightK) clues103 := by decide +kernel
#print axioms piece103
end Q6TwoAxis.Mid25.D9
