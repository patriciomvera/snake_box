import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues186 := refs25 48 3 0x28e0e160e160e0e0e160e0e0e0a120a0a120a0a0a120a0a0a06000020a4a2a2a2a2a4a2a2a2a4a2a2a0a0a0a2a0a10
theorem piece186 : Segment leftIds iso105 (grid leftK186 rightK) clues186 := by decide +kernel
#print axioms piece186
end Q6TwoAxis.Mid25.D105
