import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22_3 : State × Nat := (⟨31,225808009508429824,13854198355913360587,6⟩,225808008971558912)
theorem scan22_3 : (Fast.scan 11 v22_3.1 v22_3.2).all values.contains = true := by decide +kernel
end C24Bank.F023
