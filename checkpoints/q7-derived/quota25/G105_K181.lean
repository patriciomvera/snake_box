import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues181 := refs25 48 7 0xb0b0040002080e0e0e0e2c2c2c2c2c080000820383838380c000608240c0c0c0c0c0c0c242424240e0e0e2c0e2c11
theorem piece181 : Segment leftIds iso105 (grid leftK181 rightK) clues181 := by decide +kernel
#print axioms piece181
end Q6TwoAxis.Mid25.D105
