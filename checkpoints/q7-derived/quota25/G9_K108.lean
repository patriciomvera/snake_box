import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues108 := refs25 18 1 0x1a1a1a1a1a1a1a1a1a04040404040404040411
theorem piece108 : Segment leftIds iso9 (grid leftK108 rightK) clues108 := by decide +kernel
#print axioms piece108
end Q6TwoAxis.Mid25.D9
