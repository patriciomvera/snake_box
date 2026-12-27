import G16777238_Start
namespace Q6TwoAxis.Mid25.D16777238
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues1 := refs25 320 29 0x7f0b00498e803f42802ce28002d09008886003bc4c01de2200dd0b007286003144000a616008707004f84001ec5c00da0e0001070007820000420009a0c002b05040800800041800020800190804000005410000a0a1008100808080810101010100b
theorem piece1 : Segment leftIds iso16777238 (grid leftK1 rightK) clues1 := by decide +kernel
#print axioms piece1
end Q6TwoAxis.Mid25.D16777238
