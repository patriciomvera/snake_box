import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1 : State × Nat := (⟨10,6596506215407161344,2759099531,5⟩,6596501817360650240)
theorem early1 : (extremalMasks literal6 12 24 0 v1.1 v1.2).all values.contains = true := by decide +kernel
end C24Bank.F247
