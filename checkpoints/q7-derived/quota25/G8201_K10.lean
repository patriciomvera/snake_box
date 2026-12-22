import G8201_Start
namespace Q6TwoAxis.Mid25.D8201
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clues10 := refs25 396 23 0x45800024a000112006e89000045800024a000112001e890004d6401421200450c000083800cc2800020e001f0900008280054140042080404040403000a820100000000c00021000040400000004000008
theorem piece10 : Segment leftIds iso8201 (grid leftK10 rightK0) clues10 := fromIndex treeOK (by decide +kernel)
#print axioms piece10
end Q6TwoAxis.Mid25.D8201
