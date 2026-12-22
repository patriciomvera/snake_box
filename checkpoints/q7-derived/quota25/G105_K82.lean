import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues82 := refs25 48 5 0x564210000000342200003422004c4c5a4c4c4c5a4c4c4c5a4c1800018209918d958d8d8d8d81c000208262646262604
theorem piece82 : Segment leftIds iso105 (grid leftK82 rightK) clues82 := by decide +kernel
#print axioms piece82
end Q6TwoAxis.Mid25.D105
