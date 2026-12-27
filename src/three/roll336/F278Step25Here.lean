import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25 : State × Nat := (⟨54,6962704043423568896,91479369763029131,6⟩,2314988953095115776)
theorem early25 : (extremalMasks literal6 12 24 0 v25.1 v25.2).all values.contains = true := by decide +kernel
end C24Bank.F278
