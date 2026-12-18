import SplitMore
import F234Start
namespace C24Bank.F234
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2 : State × Nat := (⟨51,5450058618084787200,3377702678855819,6⟩,4837006118808978432)
theorem early2 : (extremalMasks literal6 12 24 0 v2.1 v2.2).all values.contains = true := by decide +kernel
end C24Bank.F234
