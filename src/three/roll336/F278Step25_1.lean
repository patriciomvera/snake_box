import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25_1 : State × Nat := (⟨62,2314988953095115776,4703165388190417035,6⟩,2314918584350938112)
theorem scan25_1 : (Fast.scan 11 v25_1.1 v25_1.2).all values.contains = true := by decide +kernel
end C24Bank.F278
