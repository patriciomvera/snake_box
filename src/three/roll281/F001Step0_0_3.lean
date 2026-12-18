import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_3 : State × Nat := (⟨34,15614700294369181696,1125917741314251,6⟩,15614695896322670592)
theorem scan0_0_3 : (Fast.scan 10 v0_0_3.1 v0_0_3.2).all values.contains = true := by decide +kernel
end C24Bank.F001
