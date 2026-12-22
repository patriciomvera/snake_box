import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues156 := refs25 48 5 0x5c4c4c4c5c4c4c4c5c0800008300004240002083c181818183c1818183c18184c4c4c4c4c10
theorem piece156 : Segment leftIds iso105 (grid leftK156 rightK) clues156 := by decide +kernel
#print axioms piece156
end Q6TwoAxis.Mid25.D105
