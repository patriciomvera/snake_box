import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues385 := refs25 18 1 0x282828282828282828161216122c2816121211
theorem piece385 : Segment leftIds iso9 (grid leftK385 rightK) clues385 := by decide +kernel
#print axioms piece385
end Q6TwoAxis.Mid25.D9
