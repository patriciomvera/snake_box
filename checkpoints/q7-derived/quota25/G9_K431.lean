import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues431 := refs25 18 1 0x1c1c18181c181c181804040000040004000011
theorem piece431 : Segment leftIds iso9 (grid leftK431 rightK) clues431 := by decide +kernel
#print axioms piece431
end Q6TwoAxis.Mid25.D9
