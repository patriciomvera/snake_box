import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues484 := refs25 18 3 0x41400020a0e240e0e240e05
theorem piece484 : Segment leftIds iso9 (grid leftK484 rightK) clues484 := by decide +kernel
#print axioms piece484
end Q6TwoAxis.Mid25.D9
