import SplitMore
import F234Start
namespace C24Bank.F234
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_2 : State × Nat := (⟨62,189849855269536768,4901042297444270219,6⟩,189779486525359104)
theorem scan4_2 : (Fast.scan 11 v4_2.1 v4_2.2).all values.contains = true := by decide +kernel
end C24Bank.F234
