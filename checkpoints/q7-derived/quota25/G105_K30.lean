import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues30 := refs25 48 7 0x150d0d0d150d01400660854000002820d0d1111111511111115111111150505050d05050d050000208343434343404
theorem piece30 : Segment leftIds iso105 (grid leftK30 rightK) clues30 := by decide +kernel
#print axioms piece30
end Q6TwoAxis.Mid25.D105
