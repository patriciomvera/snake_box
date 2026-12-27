import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues193 := refs25 48 5 0x2e4e01000082078f8383878383838783838387839393979393939793939397938b8b938b8b8780002081e1e3e1e1e04
theorem piece193 : Segment leftIds iso105 (grid leftK193 rightK) clues193 := by decide +kernel
#print axioms piece193
end Q6TwoAxis.Mid25.D105
