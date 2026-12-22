import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues180 := refs25 48 8 0x282038585858c85858c81c00020a2c2c0e0e0e2c0e0600008203838b0b0b0b0b0180002080e0e0e0e0e04
theorem piece180 : Segment leftIds iso105 (grid leftK180 rightK) clues180 := by decide +kernel
#print axioms piece180
end Q6TwoAxis.Mid25.D105
