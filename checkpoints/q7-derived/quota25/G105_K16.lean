import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues16 := refs25 48 3 0x282020a020a0202020a020202030000608020202220a2a0a0a022202020000200028080808200000000a0a0a2a0a2a1d
theorem piece16 : Segment leftIds iso105 (grid leftK16 rightK) clues16 := by decide +kernel
#print axioms piece16
end Q6TwoAxis.Mid25.D105
