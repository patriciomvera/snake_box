import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues177 := refs25 18 3 0x41c0002080a0a0a0a0a04
theorem piece177 : Segment leftIds iso9 (grid leftK177 rightK) clues177 := by decide +kernel
#print axioms piece177
end Q6TwoAxis.Mid25.D9
