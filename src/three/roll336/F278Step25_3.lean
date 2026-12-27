import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25_3 : State × Nat := (⟨22,2314988953095115776,91479369767223435,6⟩,2314988953094067200)
theorem scan25_3 : (Fast.scan 11 v25_3.1 v25_3.2).all values.contains = true := by decide +kernel
end C24Bank.F278
