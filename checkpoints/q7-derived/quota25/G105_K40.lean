import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues40 := refs25 48 7 0x17170040002085c5c5c5c5c040000858404170d0d0d171717170d0d0d0d034000208101010101004
theorem piece40 : Segment leftIds iso105 (grid leftK40 rightK) clues40 := by decide +kernel
#print axioms piece40
end Q6TwoAxis.Mid25.D105
