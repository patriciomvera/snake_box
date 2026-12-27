import SplitMore
import F078Start
namespace C24Bank.F078
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_3 : State × Nat := (⟨38,12261946310833209344,18014673744220299,6⟩,12261946224933863424)
theorem scan4_3 : (Fast.scan 11 v4_3.1 v4_3.2).all values.contains = true := by decide +kernel
end C24Bank.F078
