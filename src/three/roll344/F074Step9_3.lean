import SplitMore
import F074Start
namespace C24Bank.F074
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_3 : State × Nat := (⟨26,67872251491647488,1008806317437014155,6⟩,67872251491385344)
theorem scan9_3 : (Fast.scan 11 v9_3.1 v9_3.2).all values.contains = true := by decide +kernel
end C24Bank.F074
