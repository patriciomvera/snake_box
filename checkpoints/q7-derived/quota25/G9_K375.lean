import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues375 := refs25 18 3 0x48a04850a0b848481c000208141414141404
theorem piece375 : Segment leftIds iso9 (grid leftK375 rightK) clues375 := by decide +kernel
#print axioms piece375
end Q6TwoAxis.Mid25.D9
