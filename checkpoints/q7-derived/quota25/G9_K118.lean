import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues118 := refs25 18 3 0x30981030781010101c0002080c0c0c0c0c04
theorem piece118 : Segment leftIds iso9 (grid leftK118 rightK) clues118 := by decide +kernel
#print axioms piece118
end Q6TwoAxis.Mid25.D9
