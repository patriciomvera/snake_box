import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues32 := refs25 48 4 0x28209090911090911018000a08240404340404441404044414444444544444445444444454141414341414341e
theorem piece32 : Segment leftIds iso105 (grid leftK32 rightK) clues32 := by decide +kernel
#print axioms piece32
end Q6TwoAxis.Mid25.D105
