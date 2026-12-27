import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues153 := refs25 18 1 0x2020202020202020206060606060606060611
theorem piece153 : Segment leftIds iso9 (grid leftK153 rightK) clues153 := by decide +kernel
#print axioms piece153
end Q6TwoAxis.Mid25.D9
