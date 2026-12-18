import SplitMore
import F092Start
namespace C24Bank.F092
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v16 : State × Nat := (⟨60,3110645062994755584,5782621921615332491,6⟩,732726867288653824)
theorem early16 : (extremalMasks literal6 12 24 0 v16.1 v16.2).all values.contains = true := by decide +kernel
end C24Bank.F092
