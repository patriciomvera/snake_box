import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues172 := refs25 48 10 0x7878020001041e1e1e1e1e0200014107838387806000104000082169687070707070180002085a5a5a5a5a04
theorem piece172 : Segment leftIds iso105 (grid leftK172 rightK) clues172 := by decide +kernel
#print axioms piece172
end Q6TwoAxis.Mid25.D105
