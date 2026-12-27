import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue19j0 := refs25 240 20 0x820003c5401a2140145120015870039c4400ba10004f08004e88002742800f216006d0f000087000044c000212000104050505050502000041c0002080a100a101010101007
theorem piece19j0 : Segment leftIds iso22 (grid leftK19 right1j0) clue19j0 := fromIndex treeOK (by decide +kernel)
def clue19j240 := refs25 240 17 0x105001b8e0000c6000961200b51d00378c801644c008e28000f14050800800042000020810101010100400008500004240002080a0a0a0a0a04
theorem piece19j240 : Segment leftIds iso22 (grid leftK19 right1j240) clue19j240 := fromIndex treeOK (by decide +kernel)
def clue19j480 := refs25 235 17 0x150e0049820007c30017a1e00550d000b910001c18004e48100a1002000084800041020202020200800011d00008980004240002080a0a0a0a0a04
theorem piece19j480 : Segment leftIds iso22 (grid leftK19 right1j480) clue19j480 := fromIndex treeOK (by decide +kernel)
def clues19 := clue19j0 ++ clue19j240 ++ clue19j480
theorem piece19 : Segment leftIds iso22 (grid leftK19 rightK1) clues19 := (joinRight (joinRight piece19j0 piece19j240 rfl) piece19j480 rfl)
#print axioms piece19
end Q6TwoAxis.Mid25.D22
