import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2_2 : State × Nat := (⟨55,33538626522710016,9835861586630168779,6⟩,6517028758487040)
theorem scan2_2 : (Fast.scan 11 v2_2.1 v2_2.2).all values.contains = true := by decide +kernel
end C24Bank.F008
