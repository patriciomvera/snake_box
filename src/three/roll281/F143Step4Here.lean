import SplitMore
import F143Start
namespace C24Bank.F143
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4 : State × Nat := (⟨58,4680723752246576128,1008806316849803403,6⟩,67907435865834496)
theorem early4 : (extremalMasks literal6 12 24 0 v4.1 v4.2).all values.contains = true := by decide +kernel
end C24Bank.F143
