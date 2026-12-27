import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues168 := refs25 48 9 0x3a0000008296968e8e8e968e8180002083a3a5a5a5a5a5a06000082028e8e8e8e8e8140006080a0a0a2a0a2a05
theorem piece168 : Segment leftIds iso105 (grid leftK168 rightK) clues168 := by decide +kernel
#print axioms piece168
end Q6TwoAxis.Mid25.D105
