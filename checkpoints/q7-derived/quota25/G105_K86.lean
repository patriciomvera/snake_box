import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues86 := refs25 48 10 0x8c8c8c0400010423232323018009414002e0e00010413000001c14000208262646262604
theorem piece86 : Segment leftIds iso105 (grid leftK86 rightK) clues86 := by decide +kernel
#print axioms piece86
end Q6TwoAxis.Mid25.D105
