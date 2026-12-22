import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues400 := refs25 18 1 0x1616161616161616162c2c2c2c2c2c2c2c2c11
theorem piece400 : Segment leftIds iso9 (grid leftK400 rightK) clues400 := by decide +kernel
#print axioms piece400
end Q6TwoAxis.Mid25.D9
