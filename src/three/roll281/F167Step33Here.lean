import SplitMore
import F167Start
namespace C24Bank.F167
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v33 : State × Nat := (⟨40,5906277896545371136,576472847636013195,6⟩,5834202710321398784)
theorem early33 : (extremalMasks literal6 12 24 0 v33.1 v33.2).all values.contains = true := by decide +kernel
end C24Bank.F167
