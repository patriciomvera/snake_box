import SplitMore
import F140Start
namespace C24Bank.F140
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9_0 : State × Nat := (⟨41,11817164428315459584,15394572121227,6⟩,11673049240239603712)
theorem scan9_0 : (Fast.scan 11 v9_0.1 v9_0.2).all values.contains = true := by decide +kernel
end C24Bank.F140
