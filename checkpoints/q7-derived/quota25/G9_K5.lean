import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues5 := refs25 18 1 0x181818181818181818001a00001a1a00000011
theorem piece5 : Segment leftIds iso9 (grid leftK5 rightK) clues5 := by decide +kernel
#print axioms piece5
end Q6TwoAxis.Mid25.D9
