import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues61 := refs25 18 1 0x28282828282828282804040404040404040411
theorem piece61 : Segment leftIds iso9 (grid leftK61 rightK) clues61 := by decide +kernel
#print axioms piece61
end Q6TwoAxis.Mid25.D9
