import SplitMore
import F011Start
namespace C24Bank.F011
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10 : State × Nat := (⟨45,14937752788783071232,9042521337385163,6⟩,14937609852271460352)
theorem early10 : (extremalMasks literal6 12 24 0 v10.1 v10.2).all values.contains = true := by decide +kernel
end C24Bank.F011
