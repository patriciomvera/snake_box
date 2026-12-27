import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23_2 : State × Nat := (⟨37,4629839316184732672,81909357993820299,6⟩,4629804063093167104)
theorem scan23_2 : (Fast.scan 11 v23_2.1 v23_2.2).all values.contains = true := by decide +kernel
end C24Bank.F278
