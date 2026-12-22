import G24585_Start
namespace Q6TwoAxis.Mid25.D24585
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues3 := refs25 180 21 0xe1e010001838580000061e0600000085800043c00020e00150702080806060200024101c3c2020202020202020120003070b000000c3c0c0000010b000087800041c002a0e02020202020202020e0202140202021c021c11
theorem piece3 : Segment leftIds iso24585 (grid leftK3 rightK) clues3 := by decide +kernel
#print axioms piece3
end Q6TwoAxis.Mid25.D24585
