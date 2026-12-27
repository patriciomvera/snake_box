import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues89 := refs25 48 5 0x1636010000820985858d85858140006081a0a0a0a1a0a0a0a1a0a0a0a4858484848584848485848480626060606061d
theorem piece89 : Segment leftIds iso105 (grid leftK89 rightK) clues89 := by decide +kernel
#print axioms piece89
end Q6TwoAxis.Mid25.D105
