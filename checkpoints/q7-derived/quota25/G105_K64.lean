import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues64 := refs25 48 4 0x2829115111111151111111514909090949090909490909090951090909506c000a0a444452444444524407
theorem piece64 : Segment leftIds iso105 (grid leftK64 rightK) clues64 := by decide +kernel
#print axioms piece64
end Q6TwoAxis.Mid25.D105
