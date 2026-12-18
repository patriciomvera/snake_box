import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29 : State × Nat := (⟨54,6955948592442119168,94857069483557003,6⟩,2308233502113666048)
theorem early29 : (extremalMasks literal6 12 24 0 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F278
