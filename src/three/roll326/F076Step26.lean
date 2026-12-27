import SplitMore
import F076Start
namespace C24Bank.F076
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v26 : State × Nat := (⟨36,5570125099065147392,2314850415432224907,6⟩,5570124824187240448)
theorem scan26 : (Fast.scan 12 v26.1 v26.2).all values.contains = true := by decide +kernel
end C24Bank.F076
