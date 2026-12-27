import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues8 := refs25 48 1 0x3030503050303030503030302040202040202020402020200010000000100000001000004050404040504040405040402f
theorem piece8 : Segment leftIds iso105 (grid leftK8 rightK) clues8 := by decide +kernel
#print axioms piece8
end Q6TwoAxis.Mid25.D105
