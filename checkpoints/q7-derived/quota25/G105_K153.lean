import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues153 := refs25 48 8 0x83800041c3818181838080001040000820e0e0303030303018000208383838383804
theorem piece153 : Segment leftIds iso105 (grid leftK153 rightK) clues153 := by decide +kernel
#print axioms piece153
end Q6TwoAxis.Mid25.D105
