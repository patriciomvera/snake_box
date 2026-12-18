import SplitMore
import F009Start
namespace C24Bank.F009
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v2 : State × Nat := (⟨63,6987237188670849024,9799832789644759243,6⟩,33538626522447872)
theorem early2 : (extremalMasks literal6 12 24 0 v2.1 v2.2).all values.contains = true := by decide +kernel
end C24Bank.F009
