import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues100 := refs25 18 3 0x41c000208000000000004
theorem piece100 : Segment leftIds iso9 (grid leftK100 rightK) clues100 := by decide +kernel
#print axioms piece100
end Q6TwoAxis.Mid25.D9
