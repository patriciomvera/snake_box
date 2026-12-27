import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues147 := refs25 48 8 0xd8609000000208060606062424242424080000820181818180c00060806060624062405
theorem piece147 : Segment leftIds iso105 (grid leftK147 rightK) clues147 := by decide +kernel
#print axioms piece147
end Q6TwoAxis.Mid25.D105
