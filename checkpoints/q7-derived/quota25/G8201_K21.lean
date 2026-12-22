import G8201_Start
namespace Q6TwoAxis.Mid25.D8201
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clues21 := refs25 396 21 0x12000009780004bc00025e00012f0000918000444000210001909002584800743000aa0e002308000f8481800003e0e000f06010103030303030303040003c1000021002020606020206020208
theorem piece21 : Segment leftIds iso8201 (grid leftK21 rightK0) clues21 := fromIndex treeOK (by decide +kernel)
#print axioms piece21
end Q6TwoAxis.Mid25.D8201
