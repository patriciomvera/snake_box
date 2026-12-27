import SplitMore
import F074Start
namespace C24Bank.F074
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9 : State × Nat := (⟨58,4680688567939497984,1008806317369905291,6⟩,67872251491647488)
theorem early9 : (extremalMasks literal6 12 24 0 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F074
