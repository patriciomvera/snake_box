import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues120 := refs25 18 1 0x2626262626262626260c0c0c040c0404040411
theorem piece120 : Segment leftIds iso9 (grid leftK120 rightK) clues120 := by decide +kernel
#print axioms piece120
end Q6TwoAxis.Mid25.D9
