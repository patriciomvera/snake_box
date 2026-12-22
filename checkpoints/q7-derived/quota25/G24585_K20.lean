import G24585_Start
namespace Q6TwoAxis.Mid25.D24585
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues20 := refs25 180 20 0x70f008000c1c2c0000030f0c0c0c0c0302000044c000212000104070f0c0c0c0c0b0c0c0c0b0c0c0a0c020c0c06020c0c0c0c0c0c0000c1c2c0000070d002f83000044c000212000104000a82050281028702850180006080a0a060a0a0a05
theorem piece20 : Segment leftIds iso24585 (grid leftK20 rightK) clues20 := by decide +kernel
#print axioms piece20
end Q6TwoAxis.Mid25.D24585
