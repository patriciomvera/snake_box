import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v26_0 : State × Nat := (⟨38,6962699370499150848,73465263311323275,6⟩,6962628933035496448)
theorem scan26_0 : (Fast.scan 11 v26_0.1 v26_0.2).all values.contains = true := by decide +kernel
end C24Bank.F278
