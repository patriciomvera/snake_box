import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v30 : State × Nat := (⟨53,16755728605176398848,85849868182007947,6⟩,14413856661502690304)
theorem scan30 : (Fast.scan 12 v30.1 v30.2).all values.contains = true := by decide +kernel
end C24Bank.F145
