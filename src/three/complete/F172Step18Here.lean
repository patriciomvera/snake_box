import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v18 : State × Nat := (⟨51,11169594685813425152,21392098774261899,6⟩,10592570983556580352)
theorem early18 : (extremalMasks literal6 12 24 0 v18.1 v18.2).all values.contains = true := by decide +kernel
end C24Bank.F172
