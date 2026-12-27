import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v0_0_1 : State × Nat := (⟨48,15614700294369181696,1407375538155723,6⟩,15609633744788389888)
theorem scan0_0_1 : (Fast.scan 10 v0_0_1.1 v0_0_1.2).all values.contains = true := by decide +kernel
end C24Bank.F001
