import G9_Start
namespace Q6TwoAxis.Mid25.D9
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues325 := refs25 18 1 0x101010101010101010162a10102c10162a1011
theorem piece325 : Segment leftIds iso9 (grid leftK325 rightK) clues325 := by decide +kernel
#print axioms piece325
end Q6TwoAxis.Mid25.D9
