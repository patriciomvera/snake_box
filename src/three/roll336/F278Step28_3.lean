import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v28_3 : State × Nat := (⟨21,4614076648768410624,85849870230913163,6⟩,4614076648768410624)
theorem scan28_3 : (Fast.scan 11 v28_3.1 v28_3.2).all values.contains = true := by decide +kernel
end C24Bank.F278
