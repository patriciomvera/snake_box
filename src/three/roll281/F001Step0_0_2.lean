import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_2 : State × Nat := (⟨54,15614700294369181696,19140299070927051,6⟩,10962481879295459328)
theorem scan0_0_2 : (Fast.scan 10 v0_0_2.1 v0_0_2.2).all values.contains = true := by decide +kernel
end C24Bank.F001
