import G2105353_Start
namespace Q6TwoAxis.Mid25.D2105353
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues1 := refs25 180 18 0x60a0c0000018402000000240000113000084800041008080808080800030505000000c801c000001080000898000424000208020202020204
theorem piece1 : Segment leftIds iso2105353 (grid leftK1 rightK) clues1 := by decide +kernel
#print axioms piece1
end Q6TwoAxis.Mid25.D2105353
