import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues204 := refs25 18 2 0x2101c1c18181c181c181808
theorem piece204 : Segment leftIds iso9 (grid leftK204 rightK) clues204 := by decide +kernel
#print axioms piece204
end Q6TwoAxis.Mid25.D9
