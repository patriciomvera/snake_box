import SplitMore
import F088Start
namespace C24Bank.F088
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v26 : State × Nat := (⟨40,8212050536748285952,576472847132705931,6⟩,8139975350524313600)
theorem early26 : (extremalMasks literal6 12 24 0 v26.1 v26.2).all values.contains = true := by decide +kernel
end C24Bank.F088
