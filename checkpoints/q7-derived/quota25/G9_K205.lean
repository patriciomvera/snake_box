import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues205 := refs25 18 2 0x2101c1c18181c181c181808
theorem piece205 : Segment leftIds iso9 (grid leftK205 rightK) clues205 := by decide +kernel
#print axioms piece205
end Q6TwoAxis.Mid25.D9
