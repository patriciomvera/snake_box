import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23_1 : State × Nat := (⟨61,4629839316184732672,2387752229768560779,6⟩,4629804131812643840)
theorem scan23_1 : (Fast.scan 11 v23_1.1 v23_1.2).all values.contains = true := by decide +kernel
end C24Bank.F278
