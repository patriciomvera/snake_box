import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues480 := refs25 18 3 0xb8b8b8989898b8981c000208262626262604
theorem piece480 : Segment leftIds iso9 (grid leftK480 rightK) clues480 := by decide +kernel
#print axioms piece480
end Q6TwoAxis.Mid25.D9
