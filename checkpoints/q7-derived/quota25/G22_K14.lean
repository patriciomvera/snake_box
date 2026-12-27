import G22_Start
namespace Q6TwoAxis.Mid25.D22
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000
def clue14j0 := refs25 240 22 0x6000d160073840052c4400020e009f0c002484800d410006614005f060019858005410014a1400451b000085800044c000212000104000300000303030303040000424000208000000000004
theorem piece14j0 : Segment leftIds iso22 (grid leftK14 right1j0) clue14j0 := fromIndex treeOK (by decide +kernel)
def clue14j240 := refs25 240 18 0x20e00031900008d80144180156440047040023870007c50001a0e002b0700008d800042400020800350400008280004240002080000000000060606060609
theorem piece14j240 : Segment leftIds iso22 (grid leftK14 right1j240) clue14j240 := fromIndex treeOK (by decide +kernel)
def clue14j480 := refs25 235 16 0xa820020c20004614006b0c002987001447c001e1a00010400000000000200104b8000000000c0000000c1000011c000089800042400020800060606060605
theorem piece14j480 : Segment leftIds iso22 (grid leftK14 right1j480) clue14j480 := fromIndex treeOK (by decide +kernel)
def clues14 := clue14j0 ++ clue14j240 ++ clue14j480
theorem piece14 : Segment leftIds iso22 (grid leftK14 rightK1) clues14 := (joinRight (joinRight piece14j0 piece14j240 rfl) piece14j480 rfl)
#print axioms piece14
end Q6TwoAxis.Mid25.D22
