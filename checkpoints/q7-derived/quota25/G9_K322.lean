import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues322 := refs25 18 1 0x162a10102c10162a1016161616161616161611
theorem piece322 : Segment leftIds iso9 (grid leftK322 rightK) clues322 := by decide +kernel
#print axioms piece322
end Q6TwoAxis.Mid25.D9
