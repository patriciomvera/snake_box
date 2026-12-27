import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues83 := refs25 48 5 0x1636464656464646564646465646060616060606160606061606190000820985858d858581400060806260606060605
theorem piece83 : Segment leftIds iso105 (grid leftK83 rightK) clues83 := by decide +kernel
#print axioms piece83
end Q6TwoAxis.Mid25.D105
