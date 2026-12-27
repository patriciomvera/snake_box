import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue21j0 := refs25 240 20 0x158400004b000da22002d0600408a0037c10280000010b000084002a4200002160001070040840305030500c00021c0015090008820003c2800360e140c0c14141414141414140c0c0c0c0c0c0c0c0c140c15
theorem piece21j0 : Segment leftIds iso22 (grid leftK21 right1j0) clue21j0 := fromIndex treeOK (by decide +kernel)
def clue21j240 := refs25 240 21 0xc0c140c0300408a001254c01622014000024848025c1c181802007105000086800041800820c00010700008480004102800001504060a060a018002c24000e080c141414140c0c0c0c0c0c0a
theorem piece21j240 : Segment leftIds iso22 (grid leftK21 right1j240) clue21j240 := fromIndex treeOK (by decide +kernel)
def clue21j480 := refs25 235 21 0x12f17009582004ec2001c61a000118000087800041c01260e000117000087800041c006e0a006509002783000044c00360800170800048205000000a080c141414140c0c0c0c0c09
theorem piece21j480 : Segment leftIds iso22 (grid leftK21 right1j480) clue21j480 := fromIndex treeOK (by decide +kernel)
def clues21 := clue21j0 ++ clue21j240 ++ clue21j480
theorem piece21 : Segment leftIds iso22 (grid leftK21 rightK1) clues21 := (joinRight (joinRight piece21j0 piece21j240 rfl) piece21j480 rfl)
#print axioms piece21
end Q6TwoAxis.Mid25.D22
