import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues123 := refs25 48 7 0x410000208383818381818381818183818181818180f00008212928e0e0e0e0e0180002084a4a4a4a4a04
theorem piece123 : Segment leftIds iso105 (grid leftK123 rightK) clues123 := by decide +kernel
#print axioms piece123
end Q6TwoAxis.Mid25.D105
