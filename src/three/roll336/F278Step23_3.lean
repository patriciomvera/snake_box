import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23_3 : State × Nat := (⟨21,4629839316184732672,81909220556963979,6⟩,4629839316183684096)
theorem scan23_3 : (Fast.scan 11 v23_3.1 v23_3.2).all values.contains = true := by decide +kernel
end C24Bank.F278
