import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues16 := refs25 18 1 0x6020602060206020204020202020204040211
theorem piece16 : Segment leftIds iso9 (grid leftK16 rightK) clues16 := by decide +kernel
#print axioms piece16
end Q6TwoAxis.Mid25.D9
