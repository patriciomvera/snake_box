import SplitMore
import F075Start
namespace C24Bank.F075
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v9 : State × Nat := (⟨36,14937612323995779072,9007406220628107,6⟩,14937612049117872128)
theorem early9 : (extremalMasks literal6 12 24 0 v9.1 v9.2).all values.contains = true := by decide +kernel
end C24Bank.F075
