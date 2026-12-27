import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues472 := refs25 18 1 0xc1416140c0e0e0c0c16161616161616161611
theorem piece472 : Segment leftIds iso9 (grid leftK472 rightK) clues472 := by decide +kernel
#print axioms piece472
end Q6TwoAxis.Mid25.D9
