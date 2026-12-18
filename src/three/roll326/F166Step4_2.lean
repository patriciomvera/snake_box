import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_2 : State × Nat := (⟨50,84195326236295168,4630826318689247371,6⟩,81662034266030080)
theorem scan4_2 : (Fast.scan 11 v4_2.1 v4_2.2).all values.contains = true := by decide +kernel
end C24Bank.F166
