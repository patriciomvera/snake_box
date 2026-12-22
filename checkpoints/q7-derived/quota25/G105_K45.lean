import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues45 := refs25 48 6 0x62160001040000820c0c040c04040c0404040c040404040403c000208303030303004
theorem piece45 : Segment leftIds iso105 (grid leftK45 rightK) clues45 := by decide +kernel
#print axioms piece45
end Q6TwoAxis.Mid25.D105
