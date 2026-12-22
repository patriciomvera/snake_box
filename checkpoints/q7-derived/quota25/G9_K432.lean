import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues432 := refs25 18 1 0x16101010161016101004040000040004000011
theorem piece432 : Segment leftIds iso9 (grid leftK432 rightK) clues432 := by decide +kernel
#print axioms piece432
end Q6TwoAxis.Mid25.D9
