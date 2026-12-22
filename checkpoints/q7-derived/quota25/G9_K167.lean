import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues167 := refs25 18 1 0x8220808220808220802020202020202020211
theorem piece167 : Segment leftIds iso9 (grid leftK167 rightK) clues167 := by decide +kernel
#print axioms piece167
end Q6TwoAxis.Mid25.D9
