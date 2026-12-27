import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues252 := refs25 18 1 0x602060206020602021c1c18181c181c181811
theorem piece252 : Segment leftIds iso9 (grid leftK252 rightK) clues252 := by decide +kernel
#print axioms piece252
end Q6TwoAxis.Mid25.D9
