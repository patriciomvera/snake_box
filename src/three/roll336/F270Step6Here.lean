import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6 : State × Nat := (⟨36,7172685424014397440,4503670701195403,6⟩,7172667419511492608)
theorem early6 : (extremalMasks literal6 12 24 0 v6.1 v6.2).all values.contains = true := by decide +kernel
end C24Bank.F270
