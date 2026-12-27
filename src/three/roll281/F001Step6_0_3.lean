import SplitMore
import F001Start
namespace C24Bank.F001
open C24 SnakePairProgram C3Affine SnakeForestExtremalFast SnakePairLiteral
set_option maxHeartbeats 800000000
set_option maxRecDepth 50000
def v6_0_3 : State × Nat := (⟨34,15110297136103686144,1125917858754763,6⟩,15110292738057175040)
theorem scan6_0_3 : (Fast.scan 10 v6_0_3.1 v6_0_3.2).all values.contains = true := by decide +kernel
end C24Bank.F001
