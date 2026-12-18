import SplitMore
import F017Start
namespace C24Bank.F017
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v19 : State × Nat := (⟨40,15059351282281095168,144118486845637835,6⟩,15059333690095050752)
theorem early19 : (extremalMasks literal6 12 24 0 v19.1 v19.2).all values.contains = true := by decide +kernel
end C24Bank.F017
