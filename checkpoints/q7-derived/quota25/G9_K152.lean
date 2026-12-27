import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues152 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a18181818181818181811
theorem piece152 : Segment leftIds iso9 (grid leftK152 rightK) clues152 := by decide +kernel
#print axioms piece152
end Q6TwoAxis.Mid25.D9
