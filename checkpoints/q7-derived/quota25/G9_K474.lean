import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues474 := refs25 18 2 0x2100c0c260c0c26260c0c08
theorem piece474 : Segment leftIds iso9 (grid leftK474 rightK) clues474 := by decide +kernel
#print axioms piece474
end Q6TwoAxis.Mid25.D9
