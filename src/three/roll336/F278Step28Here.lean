import SplitMore
import F278Start
namespace C24Bank.F278
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v28 : State × Nat := (⟨53,6955948592442119168,85849870228816011,6⟩,4614076648768410624)
theorem early28 : (extremalMasks literal6 12 24 0 v28.1 v28.2).all values.contains = true := by decide +kernel
end C24Bank.F278
