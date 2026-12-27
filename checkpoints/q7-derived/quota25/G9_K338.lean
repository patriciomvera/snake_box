import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues338 := refs25 18 3 0x28000002080a0a200a0a20200a0a0a0a0a0b
theorem piece338 : Segment leftIds iso9 (grid leftK338 rightK) clues338 := by decide +kernel
#print axioms piece338
end Q6TwoAxis.Mid25.D9
