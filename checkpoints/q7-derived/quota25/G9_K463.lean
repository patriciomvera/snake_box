import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues463 := refs25 18 1 0x2a2a2a2a2a2a2a2a2a06020602060206020211
theorem piece463 : Segment leftIds iso9 (grid leftK463 rightK) clues463 := by decide +kernel
#print axioms piece463
end Q6TwoAxis.Mid25.D9
