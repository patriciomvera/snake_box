import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_1 : State × Nat := (⟨61,179914410505011200,11529215048702513355,6⟩,26756838802325504)
theorem scan0_1 : (Fast.scan 11 v0_1.1 v0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F009
