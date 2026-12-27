import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues30 := refs25 18 1 0x4040000040004000004020000060204000011
theorem piece30 : Segment leftIds iso9 (grid leftK30 rightK) clues30 := by decide +kernel
#print axioms piece30
end Q6TwoAxis.Mid25.D9
