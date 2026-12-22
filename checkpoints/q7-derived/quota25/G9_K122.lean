import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues122 := refs25 18 1 0xc0c260c0c26260c0c2626261e1e1e261e1e11
theorem piece122 : Segment leftIds iso9 (grid leftK122 rightK) clues122 := by decide +kernel
#print axioms piece122
end Q6TwoAxis.Mid25.D9
