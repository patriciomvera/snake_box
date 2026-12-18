import SplitMore
import F002Start
namespace C24Bank.F002
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v14 : State × Nat := (⟨36,16090674291225657344,9007405952168139,6⟩,16090674291225657344)
theorem early14 : (extremalMasks literal6 12 24 0 v14.1 v14.2).all values.contains = true := by decide +kernel
end C24Bank.F002
