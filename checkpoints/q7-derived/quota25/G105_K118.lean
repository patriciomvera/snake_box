import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues118 := refs25 48 7 0x410000208484828482828482828284828282828280f000082028292121212120180002080a0a0a0a0a04
theorem piece118 : Segment leftIds iso105 (grid leftK118 rightK) clues118 := by decide +kernel
#print axioms piece118
end Q6TwoAxis.Mid25.D105
