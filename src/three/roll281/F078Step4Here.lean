import SplitMore
import F078Start
namespace C24Bank.F078
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4 : State × Nat := (⟨54,16914165000784838656,18014398866313355,6⟩,12261946310833209344)
theorem early4 : (extremalMasks literal6 12 24 0 v4.1 v4.2).all values.contains = true := by decide +kernel
end C24Bank.F078
