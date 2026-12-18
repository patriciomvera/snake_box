import SplitMore
import F145Start
namespace C24Bank.F145
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v33 : State × Nat := (⟨43,16788927327984944128,72069688951091339,6⟩,16212466575681520640)
theorem early33 : (extremalMasks literal6 12 24 0 v33.1 v33.2).all values.contains = true := by decide +kernel
end C24Bank.F145
