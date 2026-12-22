import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues1 := refs25 48 1 0x626360606061646060616462404043404044414040444143202022212420202124202020030200040100000401000002f
theorem piece1 : Segment leftIds iso105 (grid leftK1 rightK) clues1 := by decide +kernel
#print axioms piece1
end Q6TwoAxis.Mid25.D105
