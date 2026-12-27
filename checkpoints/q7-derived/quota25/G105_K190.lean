import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues190 := refs25 48 5 0x504160606060606160606061606161616261616260900024100002081838181838181818381818183c180d
theorem piece190 : Segment leftIds iso105 (grid leftK190 rightK) clues190 := by decide +kernel
#print axioms piece190
end Q6TwoAxis.Mid25.D105
