import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues0 := refs25 48 1 0x606164406243206062432060404461426040430260404301240020236020220360202204210000000342200003422002f
theorem piece0 : Segment leftIds iso105 (grid leftK0 rightK) clues0 := by decide +kernel
#print axioms piece0
end Q6TwoAxis.Mid25.D105
