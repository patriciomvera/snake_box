import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues42 := refs25 48 7 0xd0d0040002082e4e3434343434060000820b8b938b8b8100002163030583058585858303030300b
theorem piece42 : Segment leftIds iso105 (grid leftK42 rightK) clues42 := by decide +kernel
#print axioms piece42
end Q6TwoAxis.Mid25.D105
