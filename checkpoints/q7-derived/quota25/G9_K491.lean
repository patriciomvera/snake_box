import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues491 := refs25 18 2 0x210162c16162c2c16161608
theorem piece491 : Segment leftIds iso9 (grid leftK491 rightK) clues491 := by decide +kernel
#print axioms piece491
end Q6TwoAxis.Mid25.D9
