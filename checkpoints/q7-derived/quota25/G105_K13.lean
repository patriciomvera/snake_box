import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues13 := refs25 48 5 0x321212121232121212321212524242425242424252424242170000858c80000060832323252325205
theorem piece13 : Segment leftIds iso105 (grid leftK13 rightK) clues13 := by decide +kernel
#print axioms piece13
end Q6TwoAxis.Mid25.D105
