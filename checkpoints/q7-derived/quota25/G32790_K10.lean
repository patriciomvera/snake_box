import G32790_Start
namespace Q6TwoAxis.Mid25.D32790
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues10 := refs25 320 28 0xbf838028464005e1000270800938e000044c026a2a00a10b00008a803cc5000e22a000107002383002043000560c0063070013828008c10002a0e0a00001684020202820282020180002120001040504040404040280004240002080a0a0a0a0a04
theorem piece10 : Segment leftIds iso32790 (grid leftK10 rightK) clues10 := by decide +kernel
#print axioms piece10
end Q6TwoAxis.Mid25.D32790
