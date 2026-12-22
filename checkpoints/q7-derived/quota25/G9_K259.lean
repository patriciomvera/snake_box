import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues259 := refs25 18 3 0x282804000208100a100a0a100a0a0a0a0a0a
theorem piece259 : Segment leftIds iso9 (grid leftK259 rightK) clues259 := by decide +kernel
#print axioms piece259
end Q6TwoAxis.Mid25.D9
