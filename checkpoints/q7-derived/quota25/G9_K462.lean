import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues462 := refs25 18 1 0xe12160a06020e0a02262a2e221e1a26221a11
theorem piece462 : Segment leftIds iso9 (grid leftK462 rightK) clues462 := by decide +kernel
#print axioms piece462
end Q6TwoAxis.Mid25.D9
