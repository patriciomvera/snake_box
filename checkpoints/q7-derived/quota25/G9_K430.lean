import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues430 := refs25 18 1 0x242c282024201c18180c1410080c0804000011
theorem piece430 : Segment leftIds iso9 (grid leftK430 rightK) clues430 := by decide +kernel
#print axioms piece430
end Q6TwoAxis.Mid25.D9
