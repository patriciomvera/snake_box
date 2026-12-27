import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues79 := refs25 48 7 0x303030300c0002120001041616161606060606060400004240002082c2c2c2c2c04
theorem piece79 : Segment leftIds iso105 (grid leftK79 rightK) clues79 := by decide +kernel
#print axioms piece79
end Q6TwoAxis.Mid25.D105
