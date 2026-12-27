import SplitMore
import F089Start
namespace C24Bank.F089
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v1_3 : State × Nat := (⟨37,15586179117366640640,9007337350153355,6⟩,15586143864275075072)
theorem scan1_3 : (Fast.scan 11 v1_3.1 v1_3.2).all values.contains = true := by decide +kernel
end C24Bank.F089
