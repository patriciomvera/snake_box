import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues79 := refs25 18 3 0x41c0002081a1a1a1a1a04
theorem piece79 : Segment leftIds iso9 (grid leftK79 rightK) clues79 := by decide +kernel
#print axioms piece79
end Q6TwoAxis.Mid25.D9
