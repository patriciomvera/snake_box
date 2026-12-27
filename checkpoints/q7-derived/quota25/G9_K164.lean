import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues164 := refs25 18 4 0x382088888808000208181818181804
theorem piece164 : Segment leftIds iso9 (grid leftK164 rightK) clues164 := by decide +kernel
#print axioms piece164
end Q6TwoAxis.Mid25.D9
