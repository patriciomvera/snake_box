import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_0 : State × Nat := (⟨55,84195326236295168,4665729215801368715,6⟩,72936327167868928)
theorem scan4_0 : (Fast.scan 11 v4_0.1 v4_0.2).all values.contains = true := by decide +kernel
end C24Bank.F166
