import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v36 : State × Nat := (⟨34,16788856942060896256,72063109061193867,6⟩,16787730767276146688)
theorem early36 : (extremalMasks literal6 12 24 0 v36.1 v36.2).all values.contains = true := by decide +kernel
end C24Bank.F145
