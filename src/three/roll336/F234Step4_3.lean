import SplitMore
import F234Start
namespace C24Bank.F234
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_3 : State × Nat := (⟨42,189849855269536768,289360677063393419,6⟩,189769590920708096)
theorem scan4_3 : (Fast.scan 11 v4_3.1 v4_3.2).all values.contains = true := by decide +kernel
end C24Bank.F234
