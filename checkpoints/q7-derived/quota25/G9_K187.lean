import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues187 := refs25 18 3 0x41c000208181818181804
theorem piece187 : Segment leftIds iso9 (grid leftK187 rightK) clues187 := by decide +kernel
#print axioms piece187
end Q6TwoAxis.Mid25.D9
