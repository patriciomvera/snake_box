import G8201_Start
namespace Q6TwoAxis.Mid25.D8201
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clues16 := refs25 396 24 0x8d000048c000222000108000c848000588009612001d0c002a838008c20003e120600000f838003c1804040c0c0c0c0c0c0c10000b0600008401818080818100002280001270000898000424000208020202020204
theorem piece16 : Segment leftIds iso8201 (grid leftK16 rightK0) clues16 := fromIndex treeOK (by decide +kernel)
#print axioms piece16
end Q6TwoAxis.Mid25.D8201
