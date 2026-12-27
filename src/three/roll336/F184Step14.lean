import SplitMore
import F184Start
namespace C24Bank.F184
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v14 : State × Nat := (⟨58,76666129603363840,11856851919496585355,6⟩,4604137451815936)
theorem scan14 : (Fast.scan 12 v14.1 v14.2).all values.contains = true := by decide +kernel
end C24Bank.F184
