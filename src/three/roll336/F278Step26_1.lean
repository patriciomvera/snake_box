import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v26_1 : State × Nat := (⟨42,6962699370499150848,73469386479927435,6⟩,6962620205661949952)
theorem scan26_1 : (Fast.scan 11 v26_1.1 v26_1.2).all values.contains = true := by decide +kernel
end C24Bank.F278
