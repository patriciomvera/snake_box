import SplitMore
import F008Start
namespace C24Bank.F008
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_2 : State × Nat := (⟨55,324029598581129216,9259400836474228939,6⟩,294756201003220992)
theorem scan0_2 : (Fast.scan 11 v0_2.1 v0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F008
