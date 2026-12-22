import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues164 := refs25 48 1 0x40446142e0c0c3826040430464646504e4e4e5846464650141430141c1c1c38141414300c0c2e0c2e0c0c0c2e0c0c0c2f
theorem piece164 : Segment leftIds iso105 (grid leftK164 rightK) clues164 := by decide +kernel
#print axioms piece164
end Q6TwoAxis.Mid25.D105
