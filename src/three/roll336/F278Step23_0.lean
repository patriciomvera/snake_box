import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v23_0 : State × Nat := (⟨55,4629839316184732672,117938017573830795,6⟩,4611824917675250688)
theorem scan23_0 : (Fast.scan 11 v23_0.1 v23_0.2).all values.contains = true := by decide +kernel
end C24Bank.F278
