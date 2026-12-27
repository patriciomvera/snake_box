import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v37 : State × Nat := (⟨10,16788856942060896256,72063091881325707,6⟩,16788856942060896256)
theorem early37 : (extremalMasks literal6 12 24 0 v37.1 v37.2).all values.contains = true := by decide +kernel
end C24Bank.F145
