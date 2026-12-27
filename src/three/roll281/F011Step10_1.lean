import SplitMore
import F011Start
namespace C24Bank.F011
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v10_1 : State × Nat := (⟨41,14937609852271460352,9044720360640715,6⟩,14793484768590954496)
theorem scan10_1 : (Fast.scan 11 v10_1.1 v10_1.2).all values.contains = true := by decide +kernel
end C24Bank.F011
