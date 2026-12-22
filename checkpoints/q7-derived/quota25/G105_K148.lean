import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues148 := refs25 48 5 0x262404040404042404040424040c0001820181010981098101010981010101898181818184800060806060624062405
theorem piece148 : Segment leftIds iso105 (grid leftK148 rightK) clues148 := by decide +kernel
#print axioms piece148
end Q6TwoAxis.Mid25.D105
