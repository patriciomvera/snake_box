import SplitMore
import F012Start
namespace C24Bank.F012
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v21 : State × Nat := (⟨18,16897698356250279936,5910974780690635,6⟩,16897698356183171072)
theorem scan21 : (Fast.scan 12 v21.1 v21.2).all values.contains = true := by decide +kernel
end C24Bank.F012
