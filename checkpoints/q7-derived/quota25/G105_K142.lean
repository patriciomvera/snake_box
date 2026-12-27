import G105_Start
namespace Q6TwoAxis.Mid25.D105
open Stabilizer Cert26.L.Pair25
set_option maxHeartbeats 90000000
set_option maxRecDepth 12000
def clues142 := refs25 48 8 0x8280004100036082606061e061e1e1e1e08000182098981898181818181c000208262626262604
theorem piece142 : Segment leftIds iso105 (grid leftK142 rightK) clues142 := by decide +kernel
#print axioms piece142
end Q6TwoAxis.Mid25.D105
