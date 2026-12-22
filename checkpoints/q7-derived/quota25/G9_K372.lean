import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues372 := refs25 18 3 0x41c000208141414141404
theorem piece372 : Segment leftIds iso9 (grid leftK372 rightK) clues372 := by decide +kernel
#print axioms piece372
end Q6TwoAxis.Mid25.D9
