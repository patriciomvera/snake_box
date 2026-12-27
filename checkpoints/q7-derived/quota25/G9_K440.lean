import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues440 := refs25 18 1 0x2626262626262626260e1616160e0e0e160e11
theorem piece440 : Segment leftIds iso9 (grid leftK440 rightK) clues440 := by decide +kernel
#print axioms piece440
end Q6TwoAxis.Mid25.D9
