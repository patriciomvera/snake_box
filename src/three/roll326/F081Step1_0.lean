import SplitMore
import F081Start
namespace C24Bank.F081
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_0 : State × Nat := (⟨59,11721510232411602944,864691128796237963,6⟩,2351762411574263808)
theorem scan1_0 : (Fast.scan 11 v1_0.1 v1_0.2).all values.contains = true := by decide +kernel
end C24Bank.F081
