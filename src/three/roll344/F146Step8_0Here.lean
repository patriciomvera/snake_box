import SplitMore
import F146Start
namespace C24Bank.F146
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v8_0 : State × Nat := (⟨38,14937682417891410944,9007680562704523,6⟩,14919597633457882112)
theorem early8_0 : (extremalMasks literal6 11 24 0 v8_0.1 v8_0.2).all values.contains = true := by decide +kernel
end C24Bank.F146
