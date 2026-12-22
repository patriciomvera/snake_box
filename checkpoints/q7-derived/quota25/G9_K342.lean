import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues342 := refs25 18 3 0x41c000208282828282804
theorem piece342 : Segment leftIds iso9 (grid leftK342 rightK) clues342 := by decide +kernel
#print axioms piece342
end Q6TwoAxis.Mid25.D9
