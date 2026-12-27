import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues133 := refs25 48 1 0x3a1212123a3a3a3a121212124e4e564e4e4e4e4e565656564e4e4e584e4e4e584e4e4e585640404056404040564040402f
theorem piece133 : Segment leftIds iso105 (grid leftK133 rightK) clues133 := by decide +kernel
#print axioms piece133
end Q6TwoAxis.Mid25.D105
