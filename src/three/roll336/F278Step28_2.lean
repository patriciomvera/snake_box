import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v28_2 : State × Nat := (⟨37,4614076648768410624,85850007667769483,6⟩,4614041464396321792)
theorem scan28_2 : (Fast.scan 11 v28_2.1 v28_2.2).all values.contains = true := by decide +kernel
end C24Bank.F278
