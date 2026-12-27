import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_1 : State × Nat := (⟨59,16405258242889875456,576460752778743947,6⟩,7035510422052536320)
theorem scan0_1 : (Fast.scan 11 v0_1.1 v0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F081
