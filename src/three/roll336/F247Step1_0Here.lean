import SplitMore
import F247Start
namespace C24Bank.F247
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0 : State × Nat := (⟨42,6596501817360650240,4400805610635,6⟩,6596421535831953408)
theorem early1_0 : (extremalMasks literal6 11 24 0 v1_0.1 v1_0.2).all values.contains = true := by decide +kernel
end C24Bank.F247
