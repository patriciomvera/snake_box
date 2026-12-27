import SplitMore
import F077Start
namespace C24Bank.F077
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0 : State × Nat := (⟨58,6987096726064857088,864691128908173451,6⟩,2374280409684115456)
theorem scan0 : (Fast.scan 12 v0.1 v0.2).all values.contains = true := by decide +kernel
end C24Bank.F077
