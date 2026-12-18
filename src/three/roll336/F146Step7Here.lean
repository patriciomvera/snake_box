import SplitMore
import F146Start
namespace C24Bank.F146
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v7 : State × Nat := (⟨57,5570195536558162944,2458965396815917195,6⟩,4921674991160001536)
theorem early7 : (extremalMasks literal6 12 24 0 v7.1 v7.2).all values.contains = true := by decide +kernel
end C24Bank.F146
