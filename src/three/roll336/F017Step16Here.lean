import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16 : State × Nat := (⟨48,15047855888212697088,144959613240886475,6⟩,15042226388678483968)
theorem early16 : (extremalMasks literal6 12 24 0 v16.1 v16.2).all values.contains = true := by decide +kernel
end C24Bank.F017
