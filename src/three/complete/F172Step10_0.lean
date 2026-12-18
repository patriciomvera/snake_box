import SplitMore
import F172Start
namespace C24Bank.F172
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10_0 : State × Nat := (⟨42,11209278551322787840,4399731614859,6⟩,11209198269794091008)
theorem scan10_0 : (Fast.scan 11 v10_0.1 v10_0.2).all values.contains = true := by decide +kernel
end C24Bank.F172
