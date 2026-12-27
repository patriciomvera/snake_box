import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues184 := refs25 48 1 0xe2e3e0e0e0e1e4e0e0e1e4e2c0c0c3c0c0c4c1c0c0c4c1c3a0a0a2a1a4a0a0a1a4a0a0a0838280848180808481808082f
theorem piece184 : Segment leftIds iso105 (grid leftK184 rightK) clues184 := by decide +kernel
#print axioms piece184
end Q6TwoAxis.Mid25.D105
