import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues346 := refs25 18 3 0x808080080002082828282028202020202009
theorem piece346 : Segment leftIds iso9 (grid leftK346 rightK) clues346 := by decide +kernel
#print axioms piece346
end Q6TwoAxis.Mid25.D9
