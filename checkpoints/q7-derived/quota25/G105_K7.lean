import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues7 := refs25 48 2 0x621610301010301010103010101000002000200000002000000040504040405040404050404023
theorem piece7 : Segment leftIds iso105 (grid leftK7 rightK) clues7 := by decide +kernel
#print axioms piece7
end Q6TwoAxis.Mid25.D105
