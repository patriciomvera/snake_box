import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues182 := refs25 48 3 0x183030b830b8303030b830303018b81818b8b8b8b81818181860000608444452444c4c5a4c4444524406060624062411
theorem piece182 : Segment leftIds iso105 (grid leftK182 rightK) clues182 := by decide +kernel
#print axioms piece182
end Q6TwoAxis.Mid25.D105
