import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues122 := refs25 48 6 0x581818181818581818185818160001040000820e0e060e06060e0606060e060606060603c000208383838383804
theorem piece122 : Segment leftIds iso105 (grid leftK122 rightK) clues122 := by decide +kernel
#print axioms piece122
end Q6TwoAxis.Mid25.D105
