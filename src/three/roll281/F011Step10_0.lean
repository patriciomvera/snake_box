import SplitMore
import F011Start
namespace C24Bank.F011
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10_0 : State × Nat := (⟨47,14937609852271460352,9183258825740491,6⟩,5714229019323662336)
theorem scan10_0 : (Fast.scan 11 v10_0.1 v10_0.2).all values.contains = true := by decide +kernel
end C24Bank.F011
