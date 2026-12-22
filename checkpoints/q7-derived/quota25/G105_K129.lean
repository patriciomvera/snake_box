import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues129 := refs25 48 7 0xc42c7c7c020001041f1f1f1f1f0200004100002081a3e1a1a3e1a1a1a3e1a1a1a1a1a0d
theorem piece129 : Segment leftIds iso105 (grid leftK129 rightK) clues129 := by decide +kernel
#print axioms piece129
end Q6TwoAxis.Mid25.D105
