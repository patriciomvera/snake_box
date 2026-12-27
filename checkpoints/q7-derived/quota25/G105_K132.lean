import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues132 := refs25 48 6 0x1c1c1c1c0600010900008200024140006084058404058585858404040400e2e0e0e0e0e11
theorem piece132 : Segment leftIds iso105 (grid leftK132 rightK) clues132 := by decide +kernel
#print axioms piece132
end Q6TwoAxis.Mid25.D105
