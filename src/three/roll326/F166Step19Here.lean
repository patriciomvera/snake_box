import SplitMore
import F166Start
namespace C24Bank.F166
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19 : State × Nat := (⟨63,52666005680291840,14123288432205668491,6⟩,16637208661327872)
theorem early19 : (extremalMasks literal6 12 24 0 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F166
