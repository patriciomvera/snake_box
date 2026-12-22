import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues487 := refs25 18 1 0x24242424242424242416241616241616162411
theorem piece487 : Segment leftIds iso9 (grid leftK487 rightK) clues487 := by decide +kernel
#print axioms piece487
end Q6TwoAxis.Mid25.D9
