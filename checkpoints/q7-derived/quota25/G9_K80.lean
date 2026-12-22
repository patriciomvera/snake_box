import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues80 := refs25 18 1 0x2020202020202020200a0a200a0a20200a0a11
theorem piece80 : Segment leftIds iso9 (grid leftK80 rightK) clues80 := by decide +kernel
#print axioms piece80
end Q6TwoAxis.Mid25.D9
