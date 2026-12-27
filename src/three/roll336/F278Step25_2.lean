import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v25_2 : State × Nat := (⟨38,2314988953095115776,91479644640936075,6⟩,2314918515631461376)
theorem scan25_2 : (Fast.scan 11 v25_2.1 v25_2.2).all values.contains = true := by decide +kernel
end C24Bank.F278
