import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues41 := refs25 48 8 0x1c83800cc1400020810000012820d000000208341010101034101010341010343434343410
theorem piece41 : Segment leftIds iso105 (grid leftK41 rightK) clues41 := by decide +kernel
#print axioms piece41
end Q6TwoAxis.Mid25.D105
