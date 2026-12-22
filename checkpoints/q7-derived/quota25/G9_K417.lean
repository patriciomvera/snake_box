import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues417 := refs25 18 3 0x41c000208141414141404
theorem piece417 : Segment leftIds iso9 (grid leftK417 rightK) clues417 := by decide +kernel
#print axioms piece417
end Q6TwoAxis.Mid25.D9
