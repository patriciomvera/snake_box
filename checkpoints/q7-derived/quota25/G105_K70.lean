import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues70 := refs25 48 8 0x1c83800cc1400020818000012820f0000002083c181818183c1818183c18183c3c3c3c3c10
theorem piece70 : Segment leftIds iso105 (grid leftK70 rightK) clues70 := by decide +kernel
#print axioms piece70
end Q6TwoAxis.Mid25.D105
