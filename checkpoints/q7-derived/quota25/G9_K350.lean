import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues350 := refs25 18 1 0x28282828282828282820202020202020202011
theorem piece350 : Segment leftIds iso9 (grid leftK350 rightK) clues350 := by decide +kernel
#print axioms piece350
end Q6TwoAxis.Mid25.D9
