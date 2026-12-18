import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19 : State × Nat := (⟨48,11169594685813425152,19421773937287307,6⟩,11096974141822075904)
theorem early19 : (extremalMasks literal6 12 24 0 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F172
