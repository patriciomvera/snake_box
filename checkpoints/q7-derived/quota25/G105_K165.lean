import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues165 := refs25 48 3 0xb8303030981010101c0066080404260426040404260404040e260e0e0e0e0e0e262626262c0404042c2c2c2c04040422
theorem piece165 : Segment leftIds iso105 (grid leftK165 rightK) clues165 := by decide +kernel
#print axioms piece165
end Q6TwoAxis.Mid25.D105
