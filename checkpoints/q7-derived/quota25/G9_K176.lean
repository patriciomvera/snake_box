import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues176 := refs25 18 3 0x41c000208020202020204
theorem piece176 : Segment leftIds iso9 (grid leftK176 rightK) clues176 := by decide +kernel
#print axioms piece176
end Q6TwoAxis.Mid25.D9
