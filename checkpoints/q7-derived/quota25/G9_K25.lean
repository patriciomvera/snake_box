import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues25 := refs25 18 1 0x40406040606040404061c060606061c1c0611
theorem piece25 : Segment leftIds iso9 (grid leftK25 rightK) clues25 := by decide +kernel
#print axioms piece25
end Q6TwoAxis.Mid25.D9
