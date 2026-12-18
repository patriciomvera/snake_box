import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨63,7133612972653412352,9223372039488819403,6⟩,179914410505011200)
theorem early0 : (extremalMasks literal6 12 24 0 v0.1 v0.2).all values.contains = true := by decide +kernel
end C24Bank.F009
