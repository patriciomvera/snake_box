import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_3 : State × Nat := (⟨47,179914410505011200,9223512776977174731,6⟩,179870430039900160)
theorem scan0_3 : (Fast.scan 11 v0_3.1 v0_3.2).all values.contains = true := by decide +kernel
end C24Bank.F009
