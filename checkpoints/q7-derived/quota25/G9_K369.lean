import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues369 := refs25 18 3 0x585804000208162c16162c2c16161616160a
theorem piece369 : Segment leftIds iso9 (grid leftK369 rightK) clues369 := by decide +kernel
#print axioms piece369
end Q6TwoAxis.Mid25.D9
