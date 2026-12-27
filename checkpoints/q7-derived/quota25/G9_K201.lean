import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues201 := refs25 18 1 0x2424241c241c1c1c1c06060606060606060611
theorem piece201 : Segment leftIds iso9 (grid leftK201 rightK) clues201 := by decide +kernel
#print axioms piece201
end Q6TwoAxis.Mid25.D9
