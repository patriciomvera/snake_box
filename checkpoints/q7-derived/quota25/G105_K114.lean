import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues114 := refs25 48 9 0x3636010000820d8d8d8d80c003610000307000082058585858d810000208161616161604
theorem piece114 : Segment leftIds iso105 (grid leftK114 rightK) clues114 := by decide +kernel
#print axioms piece114
end Q6TwoAxis.Mid25.D105
