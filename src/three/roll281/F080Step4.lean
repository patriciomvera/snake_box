import SplitMore
import F080Start
namespace C24Bank.F080
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4 : State × Nat := (⟨51,14790999114250452992,11821949293482123,6⟩,14213412462040186880)
theorem scan4 : (Fast.scan 12 v4.1 v4.2).all values.contains = true := by decide +kernel
end C24Bank.F080
