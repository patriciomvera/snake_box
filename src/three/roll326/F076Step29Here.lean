import SplitMore
import F076Start
namespace C24Bank.F076
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v29 : State × Nat := (⟨36,5611218246641647616,2305878400549572747,6⟩,5606714372136370176)
theorem early29 : (extremalMasks literal6 12 24 0 v29.1 v29.2).all values.contains = true := by decide +kernel
end C24Bank.F076
