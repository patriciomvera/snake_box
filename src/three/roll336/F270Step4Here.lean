import SplitMore
import F270Start
namespace C24Bank.F270
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4 : State × Nat := (⟨48,7172685424014397440,4785076958429323,6⟩,7100064880023048192)
theorem early4 : (extremalMasks literal6 12 24 0 v4.1 v4.2).all values.contains = true := by decide +kernel
end C24Bank.F270
