import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v26 : State × Nat := (⟨34,6962704043423568896,73464988433416331,6⟩,6962699370499150848)
theorem early26 : (extremalMasks literal6 12 24 0 v26.1 v26.2).all values.contains = true := by decide +kernel
end C24Bank.F278
