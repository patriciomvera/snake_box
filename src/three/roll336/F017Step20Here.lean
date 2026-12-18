import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v20 : State × Nat := (⟨43,15059351282281095168,144126183427032267,6⟩,15059210544792739840)
theorem early20 : (extremalMasks literal6 12 24 0 v20.1 v20.2).all values.contains = true := by decide +kernel
end C24Bank.F017
