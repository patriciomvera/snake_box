import SplitMore
import F241Start
namespace C24Bank.F241
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v4_1 : State × Nat := (⟨52,1739092250254643200,23643900845785227,6⟩,577163477672529920)
theorem scan4_1 : (Fast.scan 11 v4_1.1 v4_1.2).all values.contains = true := by decide +kernel
end C24Bank.F241
