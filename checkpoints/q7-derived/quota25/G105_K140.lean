import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues140 := refs25 48 7 0xb8901010101010901010109010300006084e4e0e2e0e0e0e0e0700008213800000e0826264e264e4e4e4e2626260a
theorem piece140 : Segment leftIds iso105 (grid leftK140 rightK) clues140 := by decide +kernel
#print axioms piece140
end Q6TwoAxis.Mid25.D105
