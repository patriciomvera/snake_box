import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16 : State × Nat := (⟨34,12622234195356286976,18014690840989835,6⟩,12622229797309775872)
theorem early16 : (extremalMasks literal6 12 24 0 v16.1 v16.2).all values.contains = true := by decide +kernel
end C24Bank.F081
