import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue2j0 := refs25 240 21 0x5d0a001383001748802422800010c007985800d42000120c003914000086800041800b60c006909001084000141400421400070808080808080808030003c14000208080808081008081008080808080c
theorem piece2j0 : Segment leftIds iso22 (grid leftK2 right1j0) clue2j0 := fromIndex treeOK (by decide +kernel)
def clue2j240 := refs25 240 22 0x2022e00350800788d800043400020c005b0600498c800cc2001120a007506003783001a414007e32000508000d8404000001208100810080808101010080000850000424000208080808080804
theorem piece2j240 : Segment leftIds iso22 (grid leftK2 right1j240) clue2j240 := fromIndex treeOK (by decide +kernel)
def clue2j480 := refs25 235 24 0x82000042402ca1200a31e0085830007c2400e244000118000087800041c00660c000505001882801041c00520a0031050009820402004000208080000028204020202020402018000a0a081010101010080807
theorem piece2j480 : Segment leftIds iso22 (grid leftK2 right1j480) clue2j480 := fromIndex treeOK (by decide +kernel)
def clues2 := clue2j0 ++ clue2j240 ++ clue2j480
theorem piece2 : Segment leftIds iso22 (grid leftK2 rightK1) clues2 := (joinRight (joinRight piece2j0 piece2j240 rfl) piece2j480 rfl)
#print axioms piece2
end Q6TwoAxis.Mid25.D22
