import SplitMore
import F054Start
namespace C24Bank.F054
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v21 : State × Nat := (⟨20,12322621675171487744,23643899185873099,6⟩,12322621675169390592)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
end C24Bank.F054
