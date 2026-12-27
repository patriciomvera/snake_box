import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues208 := refs25 18 3 0x41c000208181818181804
theorem piece208 : Segment leftIds iso9 (grid leftK208 rightK) clues208 := by decide +kernel
#print axioms piece208
end Q6TwoAxis.Mid25.D9
