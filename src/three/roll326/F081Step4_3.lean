import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_3 : State × Nat := (⟨42,11718976940575555584,289360674379059339,6⟩,11718967044970905600)
theorem scan4_3 : (Fast.scan 11 v4_3.1 v4_3.2).all values.contains = true := by decide +kernel
end C24Bank.F081
