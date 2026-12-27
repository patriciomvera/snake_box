import SplitMore
import F147Start
namespace C24Bank.F147
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0 : State × Nat := (⟨42,16981749781552431104,4398387606667,6⟩,16981669500023734272)
theorem scan1_0 : (Fast.scan 11 v1_0.1 v1_0.2).all values.contains = true := by decide +kernel
end C24Bank.F147
