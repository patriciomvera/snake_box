import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues420 := refs25 18 3 0x909004000208242c2c2c242c24242424240a
theorem piece420 : Segment leftIds iso9 (grid leftK420 rightK) clues420 := by decide +kernel
#print axioms piece420
end Q6TwoAxis.Mid25.D9
