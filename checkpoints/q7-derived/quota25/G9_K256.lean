import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues256 := refs25 18 3 0x200000060a08080808080808080812120a
theorem piece256 : Segment leftIds iso9 (grid leftK256 rightK) clues256 := by decide +kernel
#print axioms piece256
end Q6TwoAxis.Mid25.D9
