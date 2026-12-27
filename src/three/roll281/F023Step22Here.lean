import SplitMore
import F023Start
namespace C24Bank.F023
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v22 : State × Nat := (⟨63,3108252510661386240,13854198353765876939,6⟩,225808009508429824)
theorem early22 : (extremalMasks literal6 12 24 0 v22.1 v22.2).all values.contains = true := by decide +kernel
end C24Bank.F023
